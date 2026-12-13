module

public import J2.Residue.Common
public import J2.Transfer.Regular
public import J2.Transfer.Swap

/-! # Simultaneous regular charts at infinity -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Light Residue

variable {K : Type*} [Field K] {P Q : Plane K} {k l n E F : ℕ} {p : Polynomial K}

theorem Light.Deep.starts (h : Deep l (l*k) P) (hl : 0 < l)
    (he : (slice P k).eval 0 ≠ 0) : Starts P k := by
  rw [slice_border] at he
  have hn : border P ≠ 0 := fun hh => he (by rw [hh,Polynomial.coeff_zero])
  refine ⟨hn,(Polynomial.natTrailingDegree_le_of_ne_zero he).antisymm ?_⟩
  by_contra! hh
  exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hn (h.coeff (Nat.mul_lt_mul_of_pos_left hh hl))

def atInfinity (n : ℕ) (P : Plane K) := reindex (dir 1 1) n 1 P

theorem total_bound (h : P.totalDegree = n) : Bound (dir 1 1) P n := by
  intro d hd
  have hh := degree_mem hd
  rw [degree_pair,h] at hh
  rw [wt_dir,mul_one,mul_one]; omega


theorem deep_iff_dvd :
    Deep l E (translateY p P) ↔ x K^E ∣ subst (x K) (x K^l*y K+along p) P := by
  have hz : zoom l 1 (translateY p P) = subst (x K) (x K^l*y K+along p) P := by
    rw [zoom,pow_one,translateY,subst_subst,subst_x,map_add,subst_y,subst_along]
  rw [← hz]
  exact ⟨fun h => ⟨_,zoom_eq (a := l) (b := 1) h⟩,deep_of_zoom⟩

/-- Simultaneous translated bounds at infinity. The shift may be taken
of degree strictly below the zoom exponent. -/
theorem common_infinity [CharZero K] (hk : Keller P Q)
    (hb : Bound (dir 1 1) P E) (hb' : Bound (dir 1 1) Q F)
    (hp : Bound (axis 1) P k) (hs : slice P k ≠ 0) (hd : (slice P k).natDegree + k = E)
    (hm : 0 < k) (hl : 2 ≤ l) (he : E = l*k) (hg : RegularAt (atInfinity E P) k l) :
    ∃ p : Polynomial K, p.natDegree < l ∧ Deep l E (translateY p (atInfinity E P)) ∧
      Deep l F (translateY p (atInfinity F Q)) := by
  obtain ⟨p,hp'⟩ := hg
  obtain ⟨p,hp'',hD⟩ := truncate_shift (by omega : 0 < l) hp'
  have ht := deep_iff_dvd.mpr hD
  refine ⟨p,hp'',he.symm ▸ ht,?_⟩
  have hv : Starts (translateY p (atInfinity E P)) k := by
    apply ht.starts (by omega)
    rw [atInfinity,(reindex_y (w := dir 1 1) E hp).translateY_top]
    exact hb.dir_top (i := (slice P k).natDegree) (by decide) (by omega)
      (by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hs)
  obtain ⟨J,hJ,hj⟩ := hk
  have hh : localJac E F (atInfinity E P) (atInfinity F Q) =
      C J*x K^((E:ℤ)+F-(1-(-1))).toNat := by
    have hw : mixed 1 (-1) = dir 1 1 := by funext i; fin_cases i <;> rfl
    have h₀ : Bound (mixed 1 (-1)) P E := hw.symm ▸ hb
    have h₁ : Bound (mixed 1 (-1)) Q F := hw.symm ▸ hb'
    have h := column_source h₀ h₁ hj
    rw [Int.cast_neg,Int.cast_one,neg_neg,one_mul,hw] at h
    exact h
  have hu : localJac E F (translateY p (atInfinity E P)) (translateY p (atInfinity F Q)) =
      C J*x K^((E:ℤ)+F-(1-(-1))).toNat := by
    rw [translateY,localJac_subst_y,hh]
    simp [along_dy,y]
  exact Arc.counterpart_at hv hm (by exact_mod_cast he) (by omega) hu (by omega) hJ ht

end J2
