import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT.joinpath("scripts")))

import verify_laguerre_barriers as vlb  # noqa: E402


def test_ast_purity_self_audit():
    purity = vlb.ast_purity_audit(ROOT.joinpath("scripts", "verify_laguerre_barriers.py"))
    assert purity["float_literals"] == 0
    assert purity["float_calls"] == 0
    assert purity["ast_div"] == 0
    assert purity["math_imports"] == 0
    assert purity["ast_clean"] is True


def test_manifest_and_16_sha256():
    manifest = json.loads(ROOT.joinpath("certificates", "MANIFEST.json").read_text(encoding="utf-8"))
    assert len(manifest["certificates"]) == 16
    assert manifest["ast_purity"]["ast_clean"] is True
    for entry in manifest["certificates"]:
        cid = entry["id"]
        fpath = ROOT.joinpath("certificates", f"{cid}.json")
        assert fpath.exists()
        raw = fpath.read_text(encoding="utf-8").encode("utf-8")
        assert hashlib.sha256(raw).hexdigest() == entry["sha256"]


@pytest.mark.parametrize("cid", [f"C{i:02d}" for i in range(1, 17)])
def test_certificate_nonempty(cid):
    data = json.loads(ROOT.joinpath("certificates", f"{cid}.json").read_text(encoding="utf-8"))
    assert data["id"] == cid
    assert "title" in data


@pytest.mark.parametrize("n", range(1, 16))
def test_integer_ode_and_vieta_exact(n):
    P = vlb.fact_laguerre(n, 1)
    dP = vlb.poly_deriv(P)
    ddP = vlb.poly_deriv(dP)
    res = vlb.poly_add(
        vlb.poly_add(vlb.poly_shift_x(ddP), vlb.poly_sub(vlb.poly_scale(2, dP), vlb.poly_shift_x(dP))),
        vlb.poly_scale(n, P),
    )
    assert all(c == 0 for c in res)
    assert P[0] == vlb.factorial(n + 1)
    assert -2 * P[1] == n * P[0]


@pytest.mark.parametrize("n", range(6, 21))
def test_r1_h3_multi_root_decay_in_0_2(n):
    c03 = json.loads(ROOT.joinpath("certificates", "C03.json").read_text(encoding="utf-8"))
    ns = {r["n"]: r for r in c03["multi_root_n"]}
    assert n in ns
    assert ns[n]["roots_le_2"] >= 2


@pytest.mark.parametrize("n", range(2, 16))
def test_r1_h4_roots_ge3_strict_growth(n):
    br = vlb.ALL_BRACKETS[n]
    ge3 = [(lo, hi) for lo, hi in br if lo >= 3]
    for j in range(len(ge3) - 1):
        _, d2_hi_a = vlb.deriv_interval_bounds(n, *ge3[j])
        d2_lo_c, _ = vlb.deriv_interval_bounds(n, *ge3[j + 1])
        assert d2_hi_a < d2_lo_c


@pytest.mark.parametrize("x_num", [1, 2, 3, 4])
def test_sonine_theta_sign_le2(x_num):
    x = Fraction(x_num, 2)
    P = vlb.fact_laguerre(6, 1)
    dP = vlb.poly_deriv(P)
    y = vlb.poly_eval_frac(P, x)
    dy = vlb.poly_eval_frac(dP, x)
    slope_cleared = 2 * x * (x - 2) * dy * dy - 6 * y * y
    assert slope_cleared <= 0


def test_n14_near3_liouville_adversarial():
    c10 = json.loads(ROOT.joinpath("certificates", "C10.json").read_text(encoding="utf-8"))
    r14 = [r for r in c10["rows"] if r["n"] == 14][0]
    assert r14["liouville_quad_at_first"].startswith("-")
    assert r14["r_ge3_first"].startswith("3.00")


def test_k_saturation_n1_r2():
    c05 = json.loads(ROOT.joinpath("certificates", "C05.json").read_text(encoding="utf-8"))
    assert c05["global_min_k_sq"] == "1/8"
    assert len(c05["per_n"]) == 20


def test_turan_positive_c11():
    c11 = json.loads(ROOT.joinpath("certificates", "C11.json").read_text(encoding="utf-8"))
    assert c11["evaluations_positive"] == 11 * 41
