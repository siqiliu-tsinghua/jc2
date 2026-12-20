module

public import J2.Sixteen400.Moment
public import J2.FourHundred.Table
public import J2.Cover.Full
public import J2.Path.SingleOrbit

/-! # Excluding the sixteenfold branch in degree four hundred -/

@[expose] public section
noncomputable section
namespace J2.Sixteen400
open Polynomial Residue Poles Cluster GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V G S T : Plane K} {f g l A B W : K[X]} {u v z J a b : K} {i j k N m n : ℕ}

theorem branch (h : Branch P Q H z 100 3 4 80 20 5 1 20 4 16) : False := by
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 6) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have ht := h.column_positions ho
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 80 20 5 1 20 4 16).corners 3 4 = [(0,[16])] by decide +kernel,
    List.mem_singleton,Prod.mk.injEq] at hc
  have hd : L.natDegree = 16 := by rw [← Opposite.masses_total,hc.2]; rfl
  have rule {P Q R : Plane K} {f : K[X]} {J : K} (d : Data 3 4 20 4 20 6 P Q R f J)
      (hz : f.rootMultiplicity 0 = 16) (hl : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 4) : False := by
    obtain ⟨_,_,_,_,_,h'⟩ := reduce d hz hl
    exact h'.false
  apply rule (g.translate (z^5))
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
  simp [hc.2] at hm
  omega

end J2.Sixteen400

namespace J2.FourHundred

theorem track35 {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}
    (h : Routed P Q H z 3 4 80 20 80 20 5 1 20 4 16 ⟨80,5,[]⟩) : False :=
  Sixteen400.branch h.toBranch

end J2.FourHundred
