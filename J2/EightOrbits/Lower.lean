module

public import J2.Poles.Face
public import J2.Residue.Slope
public import J2.GD.Light
public import J2.Residue.WeightedPole
import J2.Approx.Nonzero
import J2.Local.Outer
import J2.HundredEight.FourTerminal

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

/-- The light test is stronger for the second polynomial. Compare
the two leading columns to obtain the same bound for the first. -/
theorem inward_bound (h : Face 2 3 33 3 33 P Q f J) (h0 : f.rootMultiplicity 0 = 9)
    (hq : Bound (inward 4 1) Q (-99)) : Bound (inward 38 11) P (-684) := by
  have hs : Starts Q 27 := Double.Column.starts h.second h.monic.ne_zero h0
  have hp : Starts P 18 := Double.Column.starts h.first h.monic.ne_zero h0
  have hj : localJac 99 66 Q P = MvPolynomial.C (-J)*x K^162 := by
    rw [localJac_swap,map_neg,neg_mul]
    exact congrArg Neg.neg h.equation
  have hl := light (E := 99) (F := 66) (u := 3) (L := 94) (d := 4) hs (by decide)
    (by decide) hq (neg_ne_zero.mpr h.jn) hj (by decide) (by decide +kernel)
  have ht : Bound (inward 38 11) Q (-1026) :=
    weaken hl (by decide) (u := 38) (v := 11) (by decide)
  let g := border (reindex (inward 38 11) (-1026) 1 Q)
  have hg : Layer 38 11 99 Q 63 g :=
    ⟨hs.top (a := 38) (b := 11) ht,(ht.border_reindex 1).symm⟩
  have hd : g.natDegree = 27 := hs.column_degree (a := 38) (b := 11) (by decide) (by decide) ht
  obtain ⟨D,F,hF⟩ := layer_exists 38 11 66 hp.nonzero
  suffices D ≤ 42 from hF.top.bound.mono (by omega)
  by_contra! hh
  have hL := GD.unit_layer (a := 38) (b := 11) (n := 162) (E := 99) (F := 66)
    (by decide) (by decide) (by simp [h.jn]) (hj.trans (mul_comm _ _))
  have hr := hg.rel hF hL (by norm_num; omega)
  have he := hr.degrees (by decide) (hg.ne (by decide)) (hF.ne (by decide)) (by rw [hd]; decide)
  rw [hd] at he
  obtain ⟨t,_,hw,hv⟩ := hF.top.faceCol_term (by decide)
  rw [faceCol,hF.row] at hv
  rw [wt_inward,hv] at hw
  norm_num at he hw
  omega

/-- The mass at zero contributes nothing in the four indicated orders. -/
theorem silent (h : Face 2 3 33 3 33 P Q f J)
    (h0 : f.rootMultiplicity 0 = 9) (hq : Bound (inward 4 1) Q (-99))
    (hj : j ≤ 3) (hg : x K^(38*j) ∣ zoom 38 11 G)
    (hv : Value P (G*Q) 18 1024 (35+4*j) v) : v = 0 := by
  obtain ⟨T,W,hw,he,rfl⟩ := hv
  have hd := inward_bound h h0 hq
  have hl := hw.zoom (by decide) he (by decide : 0 < 38) (by decide : 0 < 11)
    hd (l := 38*j+2048) (by omega)
  obtain ⟨F,hF⟩ := hg
  rw [map_mul,hF,mul_assoc] at hl
  obtain ⟨R,hr,hr'⟩ := hl.unpad
  have hs := h.source.change (by decide) (by decide : 38*18 ≤ 11*(2*33)) hd
  have hz : entry R (1031+6*j) (18-1) = 0 := by
    by_contra hx
    have hh := hr.power_global (by decide) (by omega) hx (hs.multiple F) (by decide)
    norm_num at hh
    omega
  rw [← entry_pad R (1031+6*j) (18-1) (38*j),← hr',
    show 1031+6*j+(38*j) = 11*(35+4*j)+38*(18-1) by omega, entry_zoom 38 (by decide)] at hz
  exact hz

end J2.EightOrbits
