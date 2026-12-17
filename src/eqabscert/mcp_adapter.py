"""Zero-dependency JSON-RPC 2.0 MCP Server Adapter for EqAbsCert v1.0.0.

Exposes 6 fail-closed MCP tools:
  - eqabs_saturate_cfg
  - eqabs_classify_cycles
  - eqabs_prune_lossless
  - eqabs_extract_certified
  - eqabs_retract_guard
  - eqabs_verify_cert
"""

from __future__ import annotations

import json
import sys
from typing import Any

from eqabscert.shim import (
    classify_cycles,
    extract_certified,
    prune_lossless,
    retract_guard,
    saturate_cfg,
    verify_cert,
)

MCP_PROTOCOL_VERSION = "2024-11-05"
SERVER_INFO = {"name": "eqabscert-mcp", "version": "1.0.0"}

TOOL_SPECS: list[dict[str, Any]] = [
    {
        "name": "eqabs_saturate_cfg",
        "description": (
            "Flow-sensitive abstract-interpretation equality saturation over a CFG "
            "(JSON or Python-subset source) returning a signed post-fixpoint certificate."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "program": {"description": "CFG JSON object or Python-subset source string"},
                "init_intervals": {"type": "object"},
                "widen_after": {"type": "integer", "default": 2},
            },
            "required": ["program"],
        },
    },
    {
        "name": "eqabs_classify_cycles",
        "description": (
            "Classify cyclic e-graph e-nodes into local-dead (EA3 AVX-512F), "
            "root-context-dead (EA4a Z3), topological choice freedom (EA4b), and acyclic-live."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "graph": {"description": "BHypergraph JSON object or S-expression string"},
                "root": {"type": ["integer", "null"], "default": None},
                "use_native": {"type": "boolean", "default": True},
                "exact_root_context": {"type": "boolean", "default": True},
            },
            "required": ["graph"],
        },
    },
    {
        "name": "eqabs_prune_lossless",
        "description": (
            "Losslessly delete local-dead (and optionally root-context-dead) e-nodes "
            "preserving 100% of legal acyclic DAG extractions."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "graph": {"description": "BHypergraph JSON object or S-expression string"},
                "root": {"type": ["integer", "null"], "default": None},
                "use_native": {"type": "boolean", "default": True},
                "prune_root_context_dead": {"type": "boolean", "default": True},
            },
            "required": ["graph"],
        },
    },
    {
        "name": "eqabs_extract_certified",
        "description": (
            "Extract a strict topological-rank-certified optimal acyclic DAG (EA4c) "
            "with optional Pure-Init Lean 4.37.0 proof script."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "graph": {"description": "BHypergraph JSON object or S-expression string"},
                "root": {"type": "integer", "default": 0},
                "prune_first": {"type": "boolean", "default": True},
                "emit_lean": {"type": "boolean", "default": False},
            },
            "required": ["graph"],
        },
    },
    {
        "name": "eqabs_retract_guard",
        "description": (
            "Run incremental justification-tracked DRed guard retraction verifying "
            "zero-ghost soundness (EA5)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "rules": {"type": "array"},
                "alive_guards": {"type": "array"},
                "retracted_guards": {"type": "array"},
                "num_facts": {"type": ["integer", "null"], "default": None},
            },
            "required": ["rules", "alive_guards", "retracted_guards"],
        },
    },
    {
        "name": "eqabs_verify_cert",
        "description": (
            "Fail-closed certificate verifier blocking all 12 adversarial attacks (ATK-01..ATK-12)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "cert_type": {"type": "string"},
                "payload": {"type": "object"},
            },
            "required": ["cert_type", "payload"],
        },
    },
]


def _tool_reply(data: dict[str, Any], is_error: bool = False) -> dict[str, Any]:
    return {
        "content": [{"type": "text", "text": json.dumps(data, sort_keys=True)}],
        "structuredContent": data,
        "isError": is_error,
    }


def dispatch_tool(name: str, arguments: dict[str, Any]) -> dict[str, Any]:
    """Execute one MCP tool call with strict fail-closed error handling."""
    try:
        if not isinstance(arguments, dict):
            return _tool_reply({"error": "Tool arguments must be a JSON object"}, is_error=True)

        if name == "eqabs_saturate_cfg":
            raw_init = arguments.get("init_intervals")
            parsed_init: dict[str, tuple[int | None, int | None]] | None = None
            if isinstance(raw_init, dict):
                parsed_init = {
                    str(k): (
                        None if v[0] is None else int(v[0]),
                        None if v[1] is None else int(v[1]),
                    )
                    for k, v in raw_init.items()
                }
            res = saturate_cfg(
                arguments["program"],
                init_intervals=parsed_init,
                widen_after=int(arguments.get("widen_after", 2)),
            )
            return _tool_reply(res, is_error=not bool(res.get("post_fixpoint_valid")))

        if name == "eqabs_classify_cycles":
            res = classify_cycles(
                arguments["graph"],
                root=arguments.get("root"),
                use_native=bool(arguments.get("use_native", True)),
                exact_root_context=bool(arguments.get("exact_root_context", True)),
            )
            return _tool_reply(res, is_error=False)

        if name == "eqabs_prune_lossless":
            res = prune_lossless(
                arguments["graph"],
                root=arguments.get("root"),
                use_native=bool(arguments.get("use_native", True)),
                prune_root_context_dead=bool(arguments.get("prune_root_context_dead", True)),
            )
            return _tool_reply(res, is_error=False)

        if name == "eqabs_extract_certified":
            res = extract_certified(
                arguments["graph"],
                root=int(arguments.get("root", 0)),
                prune_first=bool(arguments.get("prune_first", True)),
                emit_lean=bool(arguments.get("emit_lean", False)),
            )
            return _tool_reply(res, is_error=not bool(res.get("verified")))

        if name == "eqabs_retract_guard":
            res = retract_guard(
                rules=arguments["rules"],
                alive_guards=arguments["alive_guards"],
                retracted_guards=arguments["retracted_guards"],
                num_facts=arguments.get("num_facts"),
            )
            return _tool_reply(res, is_error=not bool(res.get("zero_ghost_verified")))

        if name == "eqabs_verify_cert":
            res = verify_cert(str(arguments["cert_type"]), arguments["payload"])
            return _tool_reply(res, is_error=not bool(res.get("valid")))

        return _tool_reply({"error": f"Unknown tool: {name}"}, is_error=True)
    except Exception as exc:
        return _tool_reply({"valid": False, "error": f"Fail-closed: {exc}"}, is_error=True)


def handle_jsonrpc_request(request: dict[str, Any]) -> dict[str, Any] | None:
    """Process a single JSON-RPC 2.0 MCP message and return a response dict (or None)."""
    req_id = request.get("id")
    method = request.get("method", "")
    params = request.get("params") or {}

    if method == "notifications/initialized":
        return None
    if method == "initialize":
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "result": {
                "protocolVersion": MCP_PROTOCOL_VERSION,
                "capabilities": {"tools": {"listChanged": False}},
                "serverInfo": SERVER_INFO,
            },
        }
    if method == "ping":
        return {"jsonrpc": "2.0", "id": req_id, "result": {}}
    if method == "tools/list":
        return {"jsonrpc": "2.0", "id": req_id, "result": {"tools": TOOL_SPECS}}
    if method == "tools/call":
        tool_name = str(params.get("name", ""))
        tool_args = params.get("arguments") or {}
        result = dispatch_tool(tool_name, tool_args)
        return {"jsonrpc": "2.0", "id": req_id, "result": result}

    return {
        "jsonrpc": "2.0",
        "id": req_id,
        "error": {"code": -32601, "message": f"Method not found: {method}"},
    }


def main() -> int:
    """Line-delimited JSON-RPC 2.0 stdio loop for MCP clients."""
    for raw_line in sys.stdin:
        line = raw_line.strip()
        if not line:
            continue
        try:
            req = json.loads(line)
        except json.JSONDecodeError as exc:
            err = {
                "jsonrpc": "2.0",
                "id": None,
                "error": {"code": -32700, "message": f"Parse error: {exc}"},
            }
            sys.stdout.write(json.dumps(err) + "\n")
            sys.stdout.flush()
            continue
        resp = handle_jsonrpc_request(req)
        if resp is not None:
            sys.stdout.write(json.dumps(resp) + "\n")
            sys.stdout.flush()
    return 0


if __name__ == "__main__":
    sys.exit(main())
