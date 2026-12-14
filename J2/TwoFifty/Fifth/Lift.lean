module

public import J2.TwoFifty.Fifth.Width
public import J2.TwoHundred.Seven.Reverse

/-! # Two lifts of the same monic root on the overlap -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty.Fifth
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q : Plane K} {J z : K} {n : ℕ} {γ : ℤ}

def precision (n : ℕ) := (24*n+28)/5

theorem top {m : ℕ} (hp : Level (dir 1 γ) Q m) (hg : 0 < γ)
    (hm : (border Q).Monic) (hd : (border Q).natDegree = m) : MonicY Q m := by
  refine ⟨hp.axis_of_level hg,?_⟩
  rw [hp.slice_corner,← hd,coeff_natDegree,hm.leadingCoeff,map_one]

variable [CharZero K] [IsAlgClosed K]

theorem Frame.lift (h : Frame P Q z J) (hq : Level (dir 1 γ) Q 50)
    (hg : 0 ≤ γ) (hn : 0 < n) :
    ∃ S, border S = X^(4*n+4)*(X+C z)^n ∧ Level (dir 1 γ) S (5*n+4) ∧
      Fold.Lower (4*n+4) S ∧ x K^(precision n) ∣ y K^40*Q^n-S^10 := by
  have hp := Approx.fold_starts (e := 10) h.q h.zn
  have hj : localJac 50 20 (center (-z) Q) (center (-z) P) = x K^66*MvPolynomial.C (-J) := by
    rw [center,localJac_subst_y,h.toPair.swapped]
    simp [x,y,mul_comm]
  obtain ⟨U,path,hs,hb⟩ := GD.unit_until (E := 50) (F := 20) (c := 4) hp
    (by decide) (by decide) hj (by simpa using h.jn) (by decide : 48 ≤ 50) (by decide +kernel)
  rw [show 5*n+4 = 4*n+4+n by omega]
  apply Approx.fold_bounded (e := 10) hg (by decide) h.zn hn rfl h.q hq h.high path hs hb
  all_goals unfold precision; omega

theorem Pair.backward (h : Pair P Q z J) (hq : Level (dir 1 2) Q 50)
    (hh : ¬∃ b, PureRow (dir 1 2) Q 50 b) (hn : 0 < n) (he : 2 ∣ n) :
    ∃ T, MonicY T (5*n) ∧ Level (dir 1 2) T (5*n) ∧
      x K^(5*n+2) ∣ (invert 2 50 Q)^n-T^10 := by
  let V := invert 2 50 Q
  have hm : MonicY V 50 := (top hq (by decide) h.monic h.degree).invert hq
  have hr (b : K) (hb : 0 < (border V).rootMultiplicity b) :
      (border V).rootMultiplicity b = 25 := by
    have ht : border V = faceCol (dir 1 2) (50*dir 1 2 1) Q := hq.border_reindex _
    rw [ht] at hb ⊢
    exact h.half (by decide) (by decide) hq hh b hb
  obtain ⟨f,hf,h₀⟩ := monic_pow_of_orders (hm.border_monic.pow n) (by decide : 0 < 10) (by
    intro b
    rw [order_pow hm.border_monic.ne_zero]
    rcases Nat.eq_zero_or_pos ((border V).rootMultiplicity b) with hb|hb
    · simp [hb]
    rw [hr b hb]
    omega)
  have hd : f.natDegree = 5*n := by
    have := congrArg natDegree h₀
    rw [natDegree_pow,natDegree_pow,hm.border_degree] at this
    omega
  have hv : Level (dir 1 2) (V^n) (10*(5*n)) := by
    convert hq.invert_level.pow n using 1
    · rfl
    · push_cast; ring
  obtain ⟨T,ht,hl,hdv⟩ := Approx.lift_bounded (l := 5*n+2) (by decide : 1 < 10)
    hf.ne_zero hd (by rw [map_pow,h₀]) (by decide) hv (by
      intro q g hq' hrow
      apply GD.dvd_of_orders (pow_ne_zero _ hf.ne_zero)
      intro b
      have ho := congrArg (fun p : Polynomial K => p.rootMultiplicity b) h₀
      rw [order_pow hm.border_monic.ne_zero,order_pow hf.ne_zero] at ho
      rw [order_pow hf.ne_zero]
      rcases Nat.eq_zero_or_pos ((border V).rootMultiplicity b) with hb|hb
      · rw [hb,mul_zero] at ho
        omega
      have hm' := hr b hb
      rw [hm'] at ho
      have hs := row_center_starts hm.border_monic.ne_zero hm'
      obtain ⟨d,hw⟩ := h.width hq hs
      have hp := (hs.shift (show border (shiftY 1 d) = X by simp [shiftY])).pow n
      have hh' := hw.pow n
      have hl' := (hrow.at_center b).shift (by decide : 0 < 1) d
      rw [map_pow,map_pow] at hl'
      rw [show n*25 = 10*f.rootMultiplicity b by omega] at hp
      rw [show (n:ℤ)* -50 = -((↑(2:ℕ):ℤ)*↑(10*f.rootMultiplicity b:ℕ)) by omega] at hh'
      rw [rootMultiplicity_eq_natTrailingDegree (p := g)]
      have := hl'.initial_order (a := 2) (b := 1) (by decide) (by omega) hp hh' (by decide)
      omega)
  exact ⟨T,top hl (by decide) (ht.symm ▸ hf) (by rw [ht,hd]),hl,hdv⟩

end J2.TwoFifty.Fifth
