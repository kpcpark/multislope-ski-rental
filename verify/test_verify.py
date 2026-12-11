"""Standalone pure-stdlib pytest verification suite for MultislopeSki."""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Any

import pytest

VERIFY_DIR = Path(__file__).resolve().parent
if str(VERIFY_DIR) not in sys.path:
    sys.path.insert(0, str(VERIFY_DIR))

from verify_multislope_ski import (  # noqa: E402
    C1_RAND,
    C2_RAND,
    EXPECTED_BARREL_BYTES,
    EXPECTED_BARREL_LINES,
    EXPECTED_BARREL_SHA256,
    EXPECTED_MASTER_SHA256,
    EXPECTED_MATHLIB_REV,
    EXPECTED_STATEMENT_SHA256,
    MASTER_THEOREMS,
    MODULE_MANIFEST,
    PRIMARY_SOURCE_SCOPE,
    b_row_int,
    catalan_tables,
    compute_q_and_depth,
    dag_shortest_path_dual,
    eval_thm1_mixture,
    m_matrix_b_exact,
    m_matrix_c_exact,
    verify_all,
    verify_dag_unit_flow,
)

ALLOWED_ENGINE_IMPORTS = frozenset({
    "__future__", "dataclasses", "fractions", "hashlib",
    "json", "math", "pathlib", "random", "re", "time", "typing",
})


@pytest.fixture(scope="module")
def report() -> dict[str, Any]:
    """Run all 5 exact zero-error checks and the 13-module + barrel static Lean audit."""
    return verify_all()


def test_01_pure_stdlib_ast_isolation() -> None:
    """Confirm verify_multislope_ski.py imports strictly from the Python standard library."""
    fp = VERIFY_DIR / "verify_multislope_ski.py"
    tree = ast.parse(fp.read_text(encoding="utf-8"), filename=str(fp))
    roots: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                roots.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
            roots.add(node.module.split(".")[0])
    assert roots.issubset(ALLOWED_ENGINE_IMPORTS), sorted(roots - ALLOWED_ENGINE_IMPORTS)


def test_02_manifest_13_modules_and_statement_purity(report: dict[str, Any]) -> None:
    """Verify exact SHA-256, line/byte counts, and zero-proof Statement.lean purity."""
    assert len(MODULE_MANIFEST) == 13
    assert len(MASTER_THEOREMS) == 7
    lean = report["lean_static_audit"]
    assert lean["passed"] is True, lean["violations"]
    assert lean["module_count"] == 13
    assert lean["total_lines"] == 14_030
    assert lean["total_bytes"] == 756_234
    assert lean["barrel_lines"] == EXPECTED_BARREL_LINES == 24
    assert lean["barrel_bytes"] == EXPECTED_BARREL_BYTES == 874
    assert lean["barrel_sha256"] == EXPECTED_BARREL_SHA256
    assert lean["max_module_lines"] == 1_757
    assert lean["total_src_theorems"] == 333
    assert lean["total_kernel_theorems"] == 367
    assert lean["total_non_internal_declarations"] == 600
    assert lean["total_internal_theorems"] == 1_288
    assert lean["total_kernel_declarations"] == 2_041
    assert lean["statement_sha256"] == EXPECTED_STATEMENT_SHA256
    assert lean["master_sha256"] == EXPECTED_MASTER_SHA256
    stmt = lean["statement_module_purity"]
    assert stmt["import_count"] == 5
    assert stmt["mathlib_only_imports"] is True
    assert stmt["forbidden_statement_tokens"] == []
    assert stmt["has_prop_specs"] is True
    assert stmt["zero_proofs"] is True
    assert lean["mathlib_manifest"]["rev"] == EXPECTED_MATHLIB_REV
    assert "heuristic" in PRIMARY_SOURCE_SCOPE["exploratory_solver_disclosure"]
    assert len(PRIMARY_SOURCE_SCOPE["open_boundaries"]) == 4


def test_03_main_thm1_randomized_rate_upper_and_quartic_yao_lower(report: dict[str, Any]) -> None:
    """Verify Main Theorem 1: 50/50 mixture upper bound (c1=1/10000) and quartic Yao lower bound (c2=60)."""
    t1 = report["checks"]["MainThm1_Randomized_Rate"]
    assert t1["status"] == "PASS" and t1["passed"] is True
    assert C1_RAND == Fraction(1, 10_000) and C2_RAND == Fraction(60)
    assert t1["exact_small_n_upper_checked"] == 9
    assert t1["exact_large_n_upper_checked"] == 241
    assert t1["adversarial_mixture_cases"] == 19
    assert t1["min_emp_c1"] >= 1.0
    assert t1["sparse_one_k"]["n"] == 200 and t1["sparse_one_k"]["nH"] == 0
    assert t1["quartic_exact_identities"] >= 20
    assert t1["quartic_step_grid_points"] >= 1_000
    assert t1["quartic_max_neg_ratio"] <= 1.0 < 12.0
    for key in ("n=201", "n=250", "n=400"):
        assert t1["yao_dag_samples"][key]["c2_emp"] <= 60.0
    mix_4, _, _, _, _ = eval_thm1_mixture([1.0, 2.0, 4.0, 8.0])
    assert mix_4 < 2.718281828459045


def test_04_main_thm2_level_bidding_dag_lp_and_ob3_nongeom(report: dict[str, Any]) -> None:
    """Verify Main Theorem 2: O(n^2) DAG LP duality, OB_2=4/3, OB_3>=102/67>3/2, LB & power-down."""
    t2 = report["checks"]["MainThm2_LevelBidding_DAG_LP"]
    assert t2["status"] == "PASS" and t2["passed"] is True
    assert t2["ob1_rand"] == "1"
    assert t2["ob2_rand"] == "4/3"
    assert t2["ob2_parametric_cases"] == 8
    assert t2["ob3_geom_124"] == "3/2"
    assert t2["ob3_nongeom"] == "102/67"
    assert t2["ob3_strict_gap"] == "3/134"
    assert t2["pointwise_lb_checks"] == 10
    assert t2["powerdown_roundtrip_checks"] == 4

    d_ng = [Fraction(1), Fraction(12, 5), Fraction(102, 25)]
    f_ng = {
        (0, 1): Fraction(42, 67), (0, 2): Fraction(25, 67),
        (1, 2): Fraction(17, 67), (1, 3): Fraction(25, 67), (2, 3): Fraction(42, 67),
    }
    p_ng = [Fraction(2125, 11323), Fraction(4200, 11323), Fraction(4998, 11323)]
    rp, rats = verify_dag_unit_flow(d_ng, f_ng)
    rd = dag_shortest_path_dual(d_ng, p_ng)
    assert rp == rd == Fraction(102, 67) and rats == [Fraction(102, 67)] * 3


def test_05_main_thm3_det_ob_59_upper_and_7_lower_cw_certs(report: dict[str, Any]) -> None:
    """Verify Main Theorem 3: lag-1 eigen-formula, 59/59 exact CW certs (m<=6), and 7/7 int CW certs (n=7..13)."""
    t3 = report["checks"]["MainThm3_DetOB_Spectral_Dichotomy"]
    assert t3["status"] == "PASS" and t3["passed"] is True
    assert t3["lag1_checked_m"] == 13
    assert t3["lag1_max_eigen_err"] < 1e-12
    assert t3["catalan_tables_le6"] == 65
    assert t3["non_lag1_cw_verified"] == 59
    assert t3["lower_witnesses_verified"] == 7
    assert t3["ob13_strictly_gt_3"] is True
    assert t3["lower_summary"]["n=7"]["bound"] == "21/8" and t3["lower_summary"]["n=7"]["min_slack"] > 0
    assert t3["lower_summary"]["n=13"]["bound"] == "3/1" and t3["lower_summary"]["n=13"]["min_slack"] > 0

    p7 = (0, 0, 1, 1, 2, 3, 5, 7)
    w7 = (400, 1051, 1699, 2360, 3012, 4101, 5662)
    q7, dep7 = compute_q_and_depth(p7)
    assert dep7[-1] == 4
    assert all(8 * b_row_int(p7, w7, i, q7) > 21 * w7[i] for i in range(7))


def test_06_main_thm4_tree_depth_unsigned_3term_and_const_lag(report: dict[str, Any]) -> None:
    """Verify Main Theorem 4: 626-table tree-depth bounds, unsigned nonnegative M_p^(B)/M_p^(C), and const-lag gap."""
    t4 = report["checks"]["MainThm4_TreeDepth_3Term_Structure"]
    assert t4["status"] == "PASS" and t4["passed"] is True
    assert t4["catalan_tables_m1_8"] == 626
    assert t4["catalan_tables_m2_8"] == 625
    assert t4["exact_rational_m_nonneg_checks"] == 66
    assert t4["const_lag_checks"] == 110
    assert t4["min_const_lag_scaled_gap"] >= 0.5
    assert len(list(catalan_tables(6))) == 42
    p_sample = (0, 0, 1, 1, 4)
    mb = m_matrix_b_exact(p_sample, Fraction(3))
    mc = m_matrix_c_exact(p_sample, Fraction(3))
    assert all(x >= 0 for row in mb for x in row)
    assert all(x >= 0 for row in mc for x in row)


def test_07_nonvacuity_and_zero_error_json_report(report: dict[str, Any]) -> None:
    """Verify all 5 Non-Vacuity witnesses and structured JSON serialization with max_abs_error == 0."""
    nv = report["checks"]["NonVacuity_5_Witnesses"]
    assert nv["status"] == "PASS" and nv["passed"] is True
    assert nv["witness_count"] == 5
    assert nv["witnesses"]["NV1_classical_ski_inst"]["opt_at_2"] == "1"
    assert nv["witnesses"]["NV2_univ12"]["ob2_rand"] == "4/3"
    assert nv["witnesses"]["NV3_univNonGeom3"]["nongeom"] == "102/67"
    assert nv["witnesses"]["NV4_tableWitness7"]["n7"]["bound"] == "21/8"
    assert nv["witnesses"]["NV4_tableWitness7"]["n13"]["bound"] == "3/1"
    assert nv["witnesses"]["NV5_constLag_3_3"]["depth_2"] == 1
    assert nv["witnesses"]["NV5_constLag_3_3"]["cw_upper_bound"] == "2"

    assert report["status"] == "PASS"
    assert report["passed"] is True
    assert report["max_abs_error"] == "0"
    assert report["checks_passed"] == 5
    assert report["checks_total"] == 5
    decoded = json.loads(json.dumps(report))
    assert decoded["status"] == "PASS" and decoded["max_abs_error"] == "0"
