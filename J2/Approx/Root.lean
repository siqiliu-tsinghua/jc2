module

public import J2.Residue.PowerEquality
public import J2.Residue.Unpad

/-!
# The approximate square root and the first nonzero error coefficient

During the descent in the reversed pole estimate one can forget the
intermediate coordinate changes. Positive shears preserve the first
nonzero coefficient of the error as a polynomial in Y.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
open Residue

variable {K : Type*} [Field K] {P S T : Plane K} {m a γ q : ℕ}

theorem MonicY.shear (h : MonicY S m) (a : ℕ) (z : K) :
    MonicY (subst (x K) (shiftY a z) S) m := by
  refine ⟨h.bound.subst (bound_x _ _) (bound_shiftY (by simp [axis]) z),?_⟩
  rw [show shiftY a z = moveY (-(Polynomial.C z*Polynomial.X^a)) by simp [shiftY,moveY],
    h.bound.slice_moveY,h.top]

theorem border_shear (P : Plane K) (ha : 0 < a) (z : K) :
    border (subst (x K) (shiftY a z) P) = border P := by
  simp [border_subst,shiftY,ha.ne']

/-- A first row bound on the error of a monic approximate square root. -/
structure Approx (P S : Plane K) (m : ℕ) : Prop where
  monic : MonicY S m
  low : Low (P-S^2) m
  first : ∀ {q : ℕ} {T : Plane K}, P-S^2 = x K^q*T → border T ≠ 0 →
    q+(border T).natDegree ≤ 2*m
  last : x K^(2*m) ∣ P-S^2 → ∃ b : K, P-S^2 = C b*x K^(2*m)

theorem Approx.undo {z : K}
    (h : Approx (subst (x K) (shiftY a z) P) S m) (ha : 0 < a) :
    Approx P (subst (x K) (shiftY a (-z)) S) m := by
  refine ⟨h.monic.shear _ _,?_,?_,?_⟩
  · have hh := h.low.subst (bound_x _ _) (bound_shiftY (n := a) (w := axis 1)
      (by simp [axis]) (-z))
    simpa [map_sub,subst_subst,shiftY,add_assoc] using hh
  · intro q T he ht
    have hh := congrArg (subst (x K) (shiftY a z)) he
    simp only [map_sub,map_pow,map_mul,subst_x,subst_subst,shiftY,map_add,subst_y,subst_C,
      map_neg,neg_mul,add_assoc,add_neg_cancel,add_zero,subst_id] at hh
    rw [← show shiftY a z = y K + C z*x K^a from rfl] at hh
    simpa only [border_shear _ ha] using h.first hh (by rw [border_shear _ ha]; exact ht)

  · rintro ⟨T,he⟩
    have hu := congrArg (subst (x K) (shiftY a z)) he
    simp only [map_sub,map_pow,map_mul,subst_x,subst_subst,shiftY,map_add,subst_y,subst_C,
      map_neg,neg_mul,add_assoc,add_neg_cancel,add_zero,subst_id] at hu
    obtain ⟨b,hb⟩ := h.last ⟨_,hu⟩
    refine ⟨b,?_⟩
    simpa [shiftY,subst_subst,add_assoc] using congrArg (subst (x K) (shiftY a (-z))) hb

theorem Bound.last_row {U : Plane K} (h : Level (dir 1 1) U m) (hd : x K^m ∣ U) :
    ∃ b : K, U = C b*x K^m := by
  by_cases hu : U = 0
  · exact ⟨0,by simp [hu]⟩
  have he : MonoAt U m 0 := by
    apply monoAt_of_unique hu
    intro d hh
    have hb := h d hh
    rw [wt_dir,dir_one] at hb
    have hx : m ≤ d 0 := by
      by_contra! hl
      have h₀ := x_dvd_entry hd hl (d 1)
      rw [entry,idx_eta] at h₀
      exact mem_support_iff.mp hh h₀
    exact exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
  obtain ⟨b,_,hb⟩ := he
  exact ⟨b,by simpa using hb⟩

theorem Bound.first_row (h : Level (dir 1 1) (x K^q*T) m) (ht : border T ≠ 0) :
    q+(border T).natDegree ≤ m := by
  have hn : (border T).coeff (border T).natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr ht
  have he : entry (x K^q*T) q (border T).natDegree ≠ 0 := by
    simpa [border_coeff,entry] using
      (entry_pad T 0 (border T).natDegree q).trans_ne (by rwa [entry,← border_coeff])
  have hb := h _ (mem_support_iff.mpr he)
  rw [wt_dir,idx_left,idx_right,dir_one] at hb
  omega

variable [CharZero K]

/-- Eliminate the Y coefficients successively, including the penultimate one. -/
theorem MonicY.free_root (h : MonicY P (2*m)) (hp : Level (dir 1 γ) P (2*m)) (hm : 0 < m) :
    ∃ S : Plane K, MonicY S m ∧ Level (dir 1 γ) S m ∧ Low (P-S^2) m := by
  suffices ∀ (S : Plane K) (a : ℤ), MonicY S m → Level (dir 1 γ) S m →
      Bound (axis 1) (P-S^2) a → a < 2*(m:ℤ) →
      ∃ U : Plane K, MonicY U m ∧ Level (dir 1 γ) U m ∧ Low (P-U^2) m by
    have hy : MonicY (y K^m) m := ⟨bound_y_pow _ _,by rw [slice_y_pow,ite_eq_left rfl]⟩
    exact this _ _ hy ((bound_y _ _).pow m) (h.sub (hy.pow 2)) (by omega)
  intro S a hs hl hr ha
  induction he : a.toNat using Nat.strong_induction_on generalizing a S with
  | h l ih =>
    by_cases hb : (m:ℤ) ≤ a
    · let W := along (slice (P-S^2) a.toNat)*y K^(a-m).toNat
      let c := (2:K)⁻¹
      let U := S+C c*W
      have hw := (along_term_bound (slice (P-S^2) a.toNat) (a-m).toNat).C_mul c
      have hu : MonicY U m := hs.add hw (by omega)
      have hv : Level (dir 1 γ) U m :=
        hl.add (((hp.sub hl.square_level).term_level hb ha.le).C_mul _)
      have hx : (2:Plane K)*C c = 1 := by
        rw [← map_ofNat (C : K →+* Plane K),← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
      have hd : P-U^2 = P-S^2-S*W-(C c*W)^2 := by
        unfold U
        linear_combination -S*W*hx
      have hr' : Bound (axis 1) (P-U^2) (a-1) := by
        rw [hd]
        exact (hs.cancel hr hb).sub ((hw.pow 2).mono (by omega))
      exact ih (a-1).toNat (by omega) U (a-1) hu hv hr' (by omega) rfl
    · exact ⟨S,hs,hl,hr.mono (by omega)⟩

theorem MonicY.approx (h : MonicY P (2*m)) (hp : Level (dir 1 1) P (2*m)) (hm : 0 < m) :
    ∃ S, Approx P S m := by
  obtain ⟨S,hs,hl,hr⟩ := h.free_root (γ := 1) hp hm
  refine ⟨S,hs,hr,?_,Bound.last_row (hp.sub hl.square_level)⟩
  intro q T he ht
  have hh := hp.sub hl.square_level
  rw [he] at hh
  exact Bound.first_row hh ht

variable [IsAlgClosed K] {Q W R : Plane K} {n i p F G H d : ℕ} {c : ℤ}

/-- A sharp residue of a power forces an approximate square with a short first row. -/
theorem Residue.Table.sharp_root (t : Table P Q W (2*m) n γ)
    (h : Table P (Q^p) R (2*m) (n*p) γ) (hm : 0 < m)
    (hj : Source P Q (2*m) F c) (hc : c ≤ (↑(2*m:ℕ):ℤ)+F)
    (hE : 2*m+G = 2*m*γ) (hF : F+H = n*γ) (hg : (γ-c)*↑(2*m:ℕ) ≤ G)
    (hr : entry R i (2*m-1) ≠ 0) (hd : i+d+(2*m-1)*γ = (n*p)*γ)
    (he : ((G:ℤ)+d-↑(H*p:ℕ))*↑(2*m:ℕ) = G) (hl : 1 ≤ γ) :
    ∃ S, Approx P S m := by
  let A := fun (U _ : Plane K) =>
    MonicY U (2*m) ∧ ((∃ S, Approx U S m) → ∃ S, Approx P S m)
  have step : ∀ {U V : Plane K} {a : ℕ} (z : K), 1 < a → a ≤ γ → A U V →
      A (subst (x K) (shiftY a z) U) (subst (x K) (shiftY a z) V) := by
    rintro U V a z ha _ ⟨hu,ht⟩
    refine ⟨hu.shear _ _,?_⟩
    rintro ⟨S,hs⟩
    exact ht ⟨_,hs.undo (by omega)⟩
  obtain ⟨U,V,⟨hu,ht⟩,hl'⟩ := t.power_lower h (by omega) hj hc hE hF hg hr hd he
    (mul_one _).symm A ⟨t.monic,id⟩ (@step) hl le_rfl (by rw [Level,dir_one]; exact t.first)
  exact ht (hu.approx hl' hm)

end J2
