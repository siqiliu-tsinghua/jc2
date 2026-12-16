module

public import J2.Poles.TripleFour
public import J2.Poles.Face
public import J2.Poles.OuterClock
public import J2.Poles.Outer
public import J2.Poles.NestedSplit
public import J2.Crossing.Direct

/-! # Reduction of the sixty rows to level two -/

@[expose] public section
noncomputable section
namespace J2.Differential
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V : Plane K} {f : K[X]} {J z : K} {γ j : ℕ} {w : Weight}

/-- A split into two groups of thirty would have denominator at most
two. Neither of the two possible denominators supports a clock pole. -/
theorem pure (h : Face 3 4 40 4 20 P Q f J) (hz : f.rootMultiplicity z = 12)
    (hx : 0 < w 0) (hy : 2*w 0 < w 1) (hp : Level w P 60) :
    ∃ u : K, PureRow w P 60 u := by
  have hv : idx 0 60 ∈ P.support := by
    apply MvPolynomial.mem_support_iff.mpr
    rw [← border_coeff,h.first,show 60 = (f^3).natDegree by rw [natDegree_pow,h.degree],
      coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (pow_ne_zero _ h.monic.ne_zero)
  have he : w 0*↑(120:ℕ) < (↑(60:ℕ):ℤ)*w 1 := by omega
  have hn : 0 < w 1 := by omega
  have ht := top_of_mem hp hv (by simp [wt_idx])
  have hd := hp.faceCol_degree hv hx hn
  have hf := ht.faceCol_ne hx.ne'
  have hu : Tall P 120 4 (f^3) := by
    refine ⟨by decide,by decide,layer_border h.first (pow_ne_zero _ h.monic.ne_zero) _,
      not_full_of_order (pow_ne_zero _ h.monic.ne_zero) (z := z) ?_ ?_,?_⟩
    · rw [order_pow h.monic.ne_zero,hz]; decide
    · rw [order_pow h.monic.ne_zero,hz,natDegree_pow,h.degree]; decide
    rw [natDegree_pow,h.degree]; decide
  have hs := (hu.outer (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) _)
    h.jn (by decide) h.equation).2 hn hx.ne' he ht
  let L := faceCol w (↑(60:ℕ)*w 1) P
  have ho (t : K) : 30 ∣ L.rootMultiplicity t := by
    obtain ⟨h₁,h₂⟩ := hs t
    unfold L
    omega
  by_contra hh
  obtain ⟨hw,t,hr,hm⟩ := outer_pole h.equation h.jn (c := 4) rfl hv (by decide) (by decide)
    hx hn he hp hh
  have hl : L.rootMultiplicity t < 60 :=
    lt_of_le_of_ne ((order_le_degree L t).trans_eq hd) (fun ht => hh ⟨t,full_multiplicity hf hd ht⟩)
  have h₀ : L.rootMultiplicity t = 30 := by
    have := ho t
    change 0 < L.rootMultiplicity t at hr
    omega
  obtain ⟨a,b,d,ha,hb,hp',hc,h₁,h₂⟩ := reduce_pair hn hx
  have hg := reduced_gaps (P := P) (A := ↑(60:ℕ)*w 1) hc hp' h₂ h₁
  have hb' : b ≤ 2 := by
    by_cases ht : t = 0
    · subst t
      obtain ⟨v,_,hpos,hv⟩ := hg.order_at_zero hf (hl.trans_eq hd.symm)
      have h' := Nat.mul_le_mul_left b (Nat.le_of_dvd hpos (ho v))
      change L.rootMultiplicity 0+b*L.rootMultiplicity v ≤ L.natDegree at hv
      change L.natDegree = 60 at hd
      rw [hd] at hv
      change b*30 ≤ b*L.rootMultiplicity v at h'
      omega
    have hv := (hg.order_bound ht).trans_eq hd
    change b*L.rootMultiplicity t ≤ 60 at hv
    rw [h₀] at hv
    omega
  have hs' : 2*b < a := by
    rw [h₁,h₂,← mul_assoc,mul_comm 2 d,mul_assoc] at hy
    exact_mod_cast lt_of_mul_lt_mul_left hy hp'.le
  have hw' : a < 4*b := by
    rw [h₁,h₂,mul_assoc,mul_comm (b:ℤ)] at hw
    exact_mod_cast lt_of_mul_lt_mul_left hw hp'.le
  have hh' : 2*a-4*b ∣ 4*b-a := by
    rw [← Int.natCast_dvd_natCast,Nat.cast_sub (by omega : 4*b ≤ 2*a),Nat.cast_sub hw'.le]
    apply (mul_dvd_mul_iff_left (show d*30 ≠ 0 by positivity)).mp
    change (↑(60:ℕ):ℤ)*w 1-w 0*↑(120:ℕ) ∣
      (w 0*↑(4:ℕ)-w 1)*↑(L.rootMultiplicity t) at hm
    rw [h₁,h₂,h₀] at hm
    push_cast at hm ⊢
    convert hm using 1 <;> ring
  have check : ∀ a : Fin 8, ∀ b : Fin 3,
      2*b.val < a.val → a.val < 4*b.val → ¬ 2*a.val-4*b.val ∣ 4*b.val-a.val := by decide +kernel
  exact check ⟨a,by omega⟩ ⟨b,by omega⟩ hs' hw' hh'

theorem lower (h : Face 3 4 40 4 20 P Q f J) (hz : f.rootMultiplicity z = 12)
    (hg : 2 ≤ γ) (hp : Level (dir 1 γ) P 60) :
    ∃ U V, Face 3 4 40 4 20 U V f J ∧ Bound (dir 1 2) U 120 := by
  induction γ,hg using Nat.le_induction generalizing P Q with
  | base => exact ⟨_,_,h,hp⟩
  | succ i hi ih =>
    obtain ⟨u,hu⟩ := pure h hz (by simp) (by simp; omega) hp
    obtain ⟨hb,hf⟩ := hu.translate hp (by simp) (n := i+1) (by simp)
    have h' := h.shear (i := i+1) u (by omega)
    refine ih h' (advance hb hf (by decide) (by simp) rfl (by simp) ?_)
    intro a b ha hb ht
    apply pure h' hz _ _ ht
    · simp [blend]; omega
    simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
    have hi' : 2 ≤ (i:ℤ) := by omega
    nlinarith

end J2.Differential
