module

public import J2.Minors.Permutation
public import J2.RationalMinors.ShiftThree
public import J2.Poles.Face
import J2.CommonRow.Exterior

/-! # A third minor whose first two columns are exchanged at the leading order -/

@[expose] public section
noncomputable section
namespace J2.CubicPrime
open Polynomial Residue Poles Minors Hankel

variable {K : Type*} [Field K] {P Q R U V H G T : Plane K} {f g : K[X]}
    {z w x₀ J v : K} {a i j k l N D c B p γ : ℕ} {M : ℕ → K[X]}

/-- After expansion all entries at the limiting weight vanish except the
two first moments and the fourth moment. -/
theorem third (h : ∀ j ≤ 4, ∀ i, 3*i ≤ a*(k+1+j) →
      ((M j).coeff i ≠ 0 ↔ 3*i = a*(k+1+j)))
    (hk : (k = 10 ∧ a = 4) ∨ (k = 16 ∧ a = 2)) :
    (principal M 3).det.coeff (a*(k+3)) ≠ 0 := by
  let W (j : ℕ) := a*(k+1+j)
  let u (j : ℕ) := (expand K 3 (M j)).coeff (W j)
  have hh (j : ℕ) (hj : j ≤ 4) : At (W j) (expand K 3 (M j)) (u j) := by
    apply expanded_at (by decide)
    intro i hi
    exact not_ne_iff.mp (fun hh => hi.ne ((h j hj i hi.le).mp hh))
  have hn (j : ℕ) (hj : j ≤ 4) : u j ≠ 0 ↔ 3 ∣ a*(k+1+j) := by
    rw [show u j = _ from coeff_expand (by decide : 0 < 3) (M j) (W j)]
    unfold W
    split
    next hd =>
      have hi := Nat.mul_div_cancel' hd
      exact iff_of_true ((h j hj _ hi.le).mpr hi) hd
    next hd => exact iff_of_false (not_ne_iff.mpr rfl) hd
  have z₀ := not_ne_iff.mp (mt (hn 0 (by decide)).mp (by
    rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide))
  have z₂ := not_ne_iff.mp (mt (hn 2 (by decide)).mp (by
    rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide))
  have z₃ := not_ne_iff.mp (mt (hn 3 (by decide)).mp (by
    rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide))
  have h₁ := (hn 1 (by decide)).mpr (by rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
  have h₄ := (hn 4 (by decide)).mpr (by rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
  let π := (expand K 3).toRingHom
  let A : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r s => u (r.val+s.val)
  have ha : A.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    norm_num [A,z₀,z₂,z₃,h₁,h₄]
  have ht := At.det (A := π.mapMatrix (principal M 3)) (G := A)
    (r := fun r => W r.val) (s := fun s => a*s.val) (fun r s => by
      rw [show W r.val+a*s.val = W (r.val+s.val) by unfold W; ring]
      exact hh _ (by omega))
  rw [show (∑ r : Fin 3, W r.val)+(∑ s : Fin 3, a*s.val) = a*(k+3)*3 by
    simp [Fin.sum_univ_succ,W]; ring,← RingHom.map_det] at ht
  have he := ht.coeff.trans_ne ha
  change (expand K 3 _).coeff _ ≠ 0 at he
  rwa [coeff_expand_mul (by decide : 0 < 3)] at he

theorem move [CharZero K] (h : Face 3 4 D c B P Q f J)
    (t : Minors.Table P Q P (3*B) N 2 M) (hb : 0 < B)
    (path : Shifts 3 4 c k P Q U V) :
    Face 3 4 D c B U V f J ∧ ∃ L, Minors.Table U V U (3*B) N 2 L ∧
      (principal L 3).det = (principal M 3).det := by
  induction path with
  | refl => exact ⟨h,M,t,rfl⟩
  | @push F G R j a _ tie _ _ _ ih =>
    obtain ⟨h',L,t',he⟩ := ih
    obtain ⟨L',ht',he'⟩ := RationalMinors.shift_three t' (by omega) (C a*X^j)
    rw [show translateY (C a*X^j) = subst (x K) (shiftY j a) by simp [translateY,shiftY]] at ht'
    exact ⟨CommonRow.shear_face h' tie.ap a,L',ht',he'.trans he⟩

end J2.CubicPrime
