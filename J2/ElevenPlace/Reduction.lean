module

public import J2.ElevenAdic.Extra

/-! # The quadratic translation of the elevenfold angle cannot vanish -/

@[expose] public section
noncomputable section
namespace J2.ElevenPlace
open Polynomial ElevenFive Good IsLocalRing

variable {K : Type*} [Field K] {A B p N Z W : K[X]} {κ c : K}

theorem obstruction [CharP K 29] {t : K} (h : t = 0 ∨ t^2+20*t+25 = 0) :
    9+7*t+21*t^2+21*t^3 ≠ 0 := by
  intro he
  have h₀ : (29:K) = 0 := CharP.cast_eq_zero K 29
  apply one_ne_zero (α := K)
  rcases h with rfl|h
  · linear_combination 13*he-4*h₀
  · linear_combination (-14*t-13)*he+(4*t^2-6*t+14)*h+
      (10*t^4+17*t^3+13*t^2+3*t-8)*h₀

theorem exclude [CharZero K] [IsAlgClosed K]
    (ha : Angle A B κ) (hf : Flow A p N Z W c 0) : False := by
  obtain ⟨O,hp⟩ := Good.over_prime K (by decide : Nat.Prime 29)
  have hu := (rev_normal ha.da (by decide)).1
  have hh := (hf.reverse ha.za).scale hu one_ne_zero
  obtain ⟨s,hs⟩ := ha.pure.setup_packet O hh
  obtain ⟨hn,_,t,ht,_,_,hd⟩ := ElevenAdic.extra s
  rw [hs (mul_zero _),map_zero] at hd
  exact mul_ne_zero (obstruction ht) (pow_ne_zero _ hn) hd.symm

end J2.ElevenPlace
