module

public import J2.ElevenThird.Transport
public import J2.ElevenFive.Flow

/-! # Polynomial primitive of the transported third row -/

@[expose] public section
noncomputable section
namespace J2.ElevenThird
open Polynomial GD ElevenFive

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l R L W H I : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


theorem move_div (hU : X ∣ U) (hf : X ∣ f) (V : K[X]) (n : ℕ) :
    X ∣ move U V n f :=
  dvd_sub (dvd_mul_of_dvd_left hU _) (dvd_mul_of_dvd_right hf _)

theorem primitive (h : Angle A B κ) (hU : X ∣ U)
    (hp : p = U*derivative A-3*V*A) (hq : q = U*derivative B-5*V*B)
    (hq' : X^2 ∣ q) (ht : X ∣ T) (hL : X ∣ L)
    (hl : Variation 7 A B p q) (hs : Second A B p q S T) (hh : Third A B p q S T R L) :
    ∃ I, X^2 ∣ I ∧ theta 5 3 A I = 5*(X^3*residual U V 1 p S R) := by
  have hp' : p = move U V 3 A := by simpa [move] using hp
  have hq'' : q = move U V 5 B := by simpa [move] using hq
  have hr : X ∣ residual U V 3 q T L := by
    have h₁ := move_div hU ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hq') V 4
    apply dvd_add
    · exact dvd_sub (dvd_mul_of_dvd_right hL _) (dvd_mul_of_dvd_right (move_div hU ht V _) _)
    exact dvd_mul_of_dvd_right (move_div hU h₁ V 3) _
  have hd : X^2 ∣ 5*B*residual U V 1 p S R-3*A*residual U V 3 q T L := by
    apply dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h.zb _) _)
    rw [sq]
    exact mul_dvd_mul (dvd_mul_of_dvd_right h.za _) hr
  obtain ⟨I,hI,_,he⟩ := h.parameter hd (transport hp' hq'' hl hs hh)
  exact ⟨I,hI,by simpa using he⟩

end J2.ElevenThird
