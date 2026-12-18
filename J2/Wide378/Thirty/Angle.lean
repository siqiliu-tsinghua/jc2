module

public import J2.Wide378.Thirty.Bezout
public import J2.Mother26.Angle.Lift

/-! # The angle has nonzero Hankel determinant by specialization at 37 -/

@[expose] public section
noncomputable section
namespace J2.Wide378.Thirty
open Polynomial
open scoped Classical

open Good GD IsLocalRing Mother26.Angle Mother26.Angle.Data

variable {K : Type*} [Field K] {f g A B s : K[X]} {t u L : K}

private theorem no_common [CharP K 37] (ht : poly t modulus = 0)
    (hz : det (poly t v7) (poly t v8) (poly t v9) (poly t v10) (poly t v11) = 0) : False := by
  have h := Bi.compatible 0 t
  have ho := map_det h (Bi.line_ok 0 t v7) (Bi.line_ok 0 t v8)
    (Bi.line_ok 0 t v9) (Bi.line_ok 0 t v10) (Bi.line_ok 0 t v11)
  have hh := h.sub ((h.mul ho (Bi.line_ok 0 t inverse)).add
    ((Bi.line_ok 0 t modulus).mul (Bi.line_ok 0 t companion))) (h.nat 1)
  have he := Bi.Reads.zero hh bezout
  simp [ht,hz] at he

theorem nonzero [CharZero K] [IsAlgClosed K] (h : Terminal 2 3 11 2 27 A B f g u L)
    (hs : Jet 1 2 12 f s) (ds : s.natDegree ≤ 11) :
    det (s.coeff 7) (s.coeff 8) (s.coeff 9) (s.coeff 10) (s.coeff 11) ≠ 0 := by
  intro hz
  obtain ⟨O,hO⟩ := over_prime K (by decide : Nat.Prime 37)
  let := closed_residue O
  obtain ⟨c,hc,he⟩ := h.bracket
  have ha := theta_le 3 2 f g
  rw [he,natDegree_C_mul hc,natDegree_X_pow] at ha
  have df := h.small.low
  have dg := h.large.low
  obtain ⟨a,F,G,H,S,_,_,hr,hb,dF,dG,dH,hn,hd,h0,hq⟩ :=
    jet_reduction (n := 11) (by decide : 2 < 37) (residue O) (by decide : 0 < 3)
      (by decide : 0 < 2) (by decide : 0 < 27) h.small.base h.large.base hc he (by omega) hs ds
  have hm := hb.map (residue O)
  have hl := last_degree hm (by omega) (by omega) hn hd
  have hj : Jet 1 2 12 (F.map (residue O)) (S.map (residue O)) :=
    ⟨by decide,by rw [← coeff_zero_eq_eval_zero,hm.f0],
      by rw [← coeff_zero_eq_eval_zero,h0],by rw [pow_one]; exact hq⟩
  have ht : Reduced (F.map (residue O)) (G.map (residue O)) (H.map (residue O)) (S.map (residue O)) :=
    ⟨hm,hj,by omega,by omega,hl⟩
  have hr' (i : ℕ) : Red O (a^i*s.coeff i) ((S.map (residue O)).coeff i) := by
    refine ⟨S.coeff i,?_,(coeff_map ..).symm⟩
    change O.subtype (S.coeff i) = _
    rw [← coeff_map,hr,coeff_dilate,mul_comm]
  have ho := map_det (red_compatible O) (hr' 7) (hr' 8) (hr' 9) (hr' 10) (hr' 11)
  rw [det_scale,hz,mul_zero] at ho
  have he := ho.of_eq_zero rfl
  have hi := ht.image
  rw [hi.seventh,hi.eighth,hi.ninth,hi.tenth,hi.eleventh,det_scale] at he
  exact no_common hi.root ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hi.nz))

end J2.Wide378.Thirty
