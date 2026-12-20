module

public import J2.ThreeNinetyEight.EightMirror
public import J2.RationalMinors.ShiftThree
import J2.RationalMinors.Regular

/-! # Equality in the third minor forces regularity up to width four -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.Extra
open Polynomial Residue Poles Minors Octuple RationalMinors ExtraOctuple Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R B : Plane K} {f g A : K[X]} {J z w u : K}
    {h i j k l m n d : ℕ} {M L : ℕ → K[X]}

open scoped Classical

theorem regular_three (ht : Minors.Table P Q B 66 n 2 M)
    (hp : border B = X^66) (hm' : Mirror P)
    (hj : localJac 264 396 P Q = MvPolynomial.C J*x K^658)
    (hi : i+(3+2*2+1)*264 < n) (ha : (principal M 3).det.coeff i ≠ 0)
    (he : ((3:ℤ)*264+i-3*396)*66 ≤ 3*3*264) : RegularAt P 66 4 := by
  have hm : 0 < 66 := by decide
  suffices ∀ k : ℕ, (∀ a b : ℕ, 0 < a → 0 < b → Wide (front P 66 a b) → b*k < a) →
      RegularAt P 66 4 from this 0 (by simp; intros; assumption)
  intro k hv
  induction hu : 264-k using Nat.strong_induction_on generalizing P Q B M k with
  | h u ih =>
    obtain ⟨R,hr,_⟩ := ht 0 (by decide)
    have hs := hr.starts hm hp (by omega)
    obtain ⟨a,b,ha',hb,hl,hw,hv'⟩ := slope hs hm (show 0 < 264 by decide)
    rcases hl.eq_or_lt with hdl|hlt
    · have hd' := weaken (u := 4) (v := 1) hw hb (by
        rw [one_mul]
        apply le_of_mul_le_mul_right _ hm
        rw [hdl,mul_comm 4 b,mul_assoc,← (show 264 = 4*66 by decide)])
      rw [Nat.cast_one,← Nat.cast_mul] at hd'
      exact ⟨0,_,by simpa [zoom] using (zoom_eq (a := 4) (b := 1) hd')⟩
    obtain ⟨hco,hwide⟩ := hv' hlt
    have hs' : Split P P (front P 66 a b) 1 1 66 a b :=
      ⟨hwide.ne,homogeneous_face _ _ _,hwide,hs.front_height ha' b,1,1,
        one_ne_zero,one_ne_zero,by simp⟩
    have hs₀ : Source P Q 264 396 2 := ⟨J,hj⟩
    have hz' := ht.allocation_at hm hp (MomentOrder.ratio_of_source hs₀) (by decide) hi
      (I := (Fin.val : Fin 3 → ℕ)) (J := Fin.val) (fun r => by omega) (fun r => by omega)
      ha he ha' hb hlt hw
    have hdeg := hs'.degree hb
    have hne : col (front P 66 a b) ≠ 0 := fun h => by rw [h,natDegree_zero] at hdeg; omega
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (col (front P 66 a b)) (by
      rw [Polynomial.degree_eq_natDegree hne,hdeg]; simp)
    have hu : (col (front P 66 a b)).rootMultiplicity z = 66 := by
      have hh := (rootMultiplicity_pos hne).mpr hz
      have ht' := (order_le_degree _ z).trans_eq hdeg
      have ht₁ : 66 ∣ 3*(col (front P 66 a b)).rootMultiplicity z := hz' z
      obtain ⟨v,hv₁⟩ := ht₁
      have ht₂ := hm'.order hlt hb (hs.top hw) z
      omega
    obtain rfl := hs'.integer hb hco hm hu
    rw [one_mul] at hlt
    have hc' := hv a 1 ha' hb hwide
    rw [one_mul] at hc'
    have ha'' := (Nat.le_mul_of_pos_right a hm).trans_lt hlt
    let U := subst (x K) (shiftY a z)
    have hG : translateY (C z*X^a) = U := by simp [U,translateY,shiftY]
    obtain ⟨L,t',he'⟩ := shift_three ht hm (C z*X^a)
    rw [hG] at t'
    have ht' : border (shiftY a z) = X := by simp [shiftY,ha'.ne']
    have hb' : border (U B) = X^66 := by simp [U,border_subst,ht',hp]
    have hj' : localJac 264 396 (U P) (U Q) = MvPolynomial.C J*x K^658 := by
      rw [show U = subst (x K) (shiftY a z) from rfl,localJac_subst_y,hj]
      simp [shiftY,y]
    have hw' : ∀ a' b' : ℕ, 0 < a' → 0 < b' → Wide (front (U P) 66 a' b') → b'*a < a' := by
      intro a' b' h₁ h₂ hw''
      obtain ⟨hb₀,hh₀⟩ := shiftY_front hw z
      exact hw''.after h₁ h₂ hb₀ (hh₀.symm ▸ hs'.translate hu)
    obtain ⟨p,hp'⟩ := ih (264-a) (by omega) t' hb' (hm'.shift (by omega) z) hj'
      (by rw [he']; exact ha) a hw' rfl
    refine ⟨p+C z*X^a,?_⟩
    simpa only [U,subst_subst,subst_x,shiftY,map_add,subst_y,subst_C,map_mul,map_pow,
      along_C,along_X,add_assoc] using hp'

end J2.ThreeNinetyEight.Extra
