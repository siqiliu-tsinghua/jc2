module

public import J2.Poles.Face
public import J2.Residue.Slope
public import J2.GD.Light
public import J2.Residue.WeightedPole

/-! # A lower bound for the first slope of a light point above the diagonal -/

@[expose] public section
noncomputable section
namespace J2.EightOrbits
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

/-- When even a pure translation would cross the original support,
the light point estimate holds without making any shifts. -/
theorem light (hs : Starts P k) (hk : 0 < k) {E F u d L : ℕ}
    (hc : u*k < E) (hp : Bound (inward d 1) P (-(E:ℤ)))
    (hJ : J ≠ 0) (hj : localJac E F P Q = MvPolynomial.C J*x K^(E+F-u))
    (hL : L ≤ E) (ht : GD.lightTestBefore E u k L = false) :
    Bound (inward L k) P (-((L:ℤ)*k)) := by
  obtain ⟨a,b,ha,hb,_,hw,hr⟩ := slope hs hk (by omega : 0 < E)
  rcases le_or_gt (b*L) (a*k) with hle|cut
  · exact weaken hw hb (by rw [mul_comm L,mul_comm k]; exact hle)
  exfalso
  have hlt := cut.trans_le (Nat.mul_le_mul_left b hL)
  obtain ⟨hco,hwide⟩ := hr hlt
  have h : Split P P (front P k a b) 1 1 k a b := by
    refine ⟨hwide.ne,homogeneous_face _ _ _,hwide,hs.front_height ha b,1,1,
      one_ne_zero,one_ne_zero,?_⟩
    simp
  obtain ⟨z,hz⟩ := GD.unit_full h hs hw hk ha hb hco hlt hc
    (hj.trans (mul_comm _ _)) (by simpa using hJ) cut ht
  obtain ⟨α,hα,heq⟩ := full_multiplicity (h.col_ne hb) (h.degree hb) hz
  have hn := h.nonzero_center hb hz
  have hv' : (col (front P k a b)).coeff 0 ≠ 0 := by
    rw [heq,coeff_zero_eq_eval_zero,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C,zero_sub]
    exact mul_ne_zero hα (pow_ne_zero _ (neg_ne_zero.mpr hn))
  obtain ⟨e,he₀,he₁⟩ := profile_hit (i := 1) hv'
  obtain ⟨hm,ht'⟩ := mem_face_iff.mp he₀
  have hb' := hp e hm
  rw [wt_inward,he₁] at ht' hb'
  norm_num at ht' hb'
  have hl'' := Nat.mul_le_mul_left b (show E ≤ e 0 by omega)
  have hm' : (b:ℤ)*e 0 = a*k := by omega
  exact hlt.not_ge (hl''.trans_eq (by exact_mod_cast hm'))

theorem nineteen (hs : Starts P 18) (hp : Bound (inward 4 1) P (-66))
    (h : Face 2 3 33 3 33 P Q f J) : Bound (inward 19 6) P (-342) := by
  have hl := light (E := 66) (F := 99) (u := 3) (L := 57) (d := 4) hs (by decide)
    (by decide) hp h.jn h.equation (by decide) (by decide +kernel)
  exact weaken hl (by decide) (u := 19) (v := 6) (by decide)

/-- The mass at zero contributes nothing in the four indicated orders. -/
theorem silent (h : Face 2 3 33 3 33 P Q f J)
    (hp : Bound (inward 4 1) P (-66))
    (hj : j ≤ 3) (hg : x K^(19*j+12) ∣ zoom 19 6 G)
    (hv : Value P (G*Q) 18 1024 (36+4*j) v) : v = 0 := by
  obtain ⟨T,W,hw,he,rfl⟩ := hv
  have hd := nineteen (hw.starts (by decide) he (by decide)) hp h
  have hl := hw.zoom (by decide) he (by decide : 0 < 19) (by decide : 0 < 6)
    hd (l := 19*j+12+1024) (by omega)
  obtain ⟨F,hF⟩ := hg
  rw [map_mul,hF,mul_assoc] at hl
  obtain ⟨R,hr,hr'⟩ := hl.unpad
  have hs := h.source.change (by decide) (by decide : 19*18 ≤ 6*(2*33)) hd
  have hz : entry R (527+5*j) (18-1) = 0 := by
    by_contra hx
    have hh := hr.power_global (by decide) (by omega) hx (hs.multiple F) (by decide)
    norm_num at hh
    omega
  rw [← entry_pad R (527+5*j) (18-1) (19*j+12),← hr',
    show 527+5*j+(19*j+12) = 6*(36+4*j)+19*(18-1) by omega, entry_zoom 19 (by decide)] at hz
  exact hz

end J2.EightOrbits
