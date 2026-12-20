module

public import J2.Twelve400.Double
public import J2.Twelve400.Low
public import J2.FourHundred.Table
public import J2.Cover.Full
public import J2.Path.SingleOrbit

/-! # Excluding the twelvefold branch in degree four hundred -/

@[expose] public section
noncomputable section
namespace J2.Twelve400
open Polynomial Residue Poles Cluster GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V G S T : Plane K} {f g l A B W : K[X]} {u v z J a b : K} {i j k N m n : ℕ}

theorem impossible (h : Data 3 4 20 4 20 6 P Q R f J)
    (hz : f.rootMultiplicity 0 = 12) (hl : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 4) : False := by
  obtain ⟨_,_,_,_,_,g|g|g⟩ := reduce h hz hl
  · exact g.low
  · exact g.doubles
  exact g.six

theorem branch (h : Branch P Q H z 100 3 4 80 20 5 1 20 4 12) : False := by
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 6) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have ht := h.column_positions ho
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 80 20 5 1 20 4 12).corners 3 4 = [(0,[12,2,2]),(0,[12,4])] by decide +kernel,
    List.mem_cons,List.mem_singleton] at hc
  have he : Opposite.masses L = [12,2,2] ∨ Opposite.masses L = [12,4] := by
    rcases hc with hc|hc
    · exact .inl (congrArg Prod.snd hc)
    exact .inr (congrArg Prod.snd hc)
  have hd : L.natDegree = 16 := by rw [← Opposite.masses_total];rcases he with he|he <;> rw [he] <;> rfl
  apply impossible (g.translate (z^5))
  · rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C];simp),eval_add,eval_X,eval_C,zero_add,
      ht.order (pow_ne_zero 5 h.root_ne),pow_one,hz]
  intro x hx
  rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C];simp),eval_add,eval_X,eval_C]
  by_cases hu : x+z^5 = 0
  · rw [hu,ht.order_zero,hd]
  rw [ht.order hu,pow_one]
  by_contra! hn
  have hm := (Opposite.masses_mem L).mpr ⟨x+z^5,(GD.root_mem ht.ne).mpr (by omega),rfl⟩
  have hh := Cover.two_orders ht.ne (show x+z^5 ≠ z^5 by simpa using hx)
  rcases he with he|he <;> simp [he] at hm <;> omega

end J2.Twelve400

namespace J2.FourHundred

theorem track33 {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}
    (h : Routed P Q H z 3 4 80 20 80 20 5 1 20 4 12 ⟨80,5,[]⟩) : False :=
  Twelve400.branch h.toBranch

end J2.FourHundred
