module

public import J2.NineSeven.Group
public import J2.Poles.NestedSplit
public import J2.PowerTrace.Side

/-! # The integral and double-cover children of the two ninefold charts -/

@[expose] public section
noncomputable section
namespace J2.NineSeven
open Polynomial Residue Poles MomentOrder Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V R H : Plane K} {z J : K} {f : K[X]} {b i j w L : ℕ}

open scoped Classical

variable {r p k d e : ℕ}

private theorem parent (h : Data r 7 12 3 12 5 P Q R f J)
    (hr : f.rootMultiplicity 0 = 9) (hs : p*r = 6)
    (hb : b ≤ 2) (t : Tie P Q r 7 9 1 b) {α β : K} (ha : α ≠ 0) (hc : β ≠ 0) :
    Parent b (P^p) Q ((MvPolynomial.C α*focus 1 b (r*9) P)^p)
      (MvPolynomial.C β*focus 1 b (7*9) Q) := by
  have hp : 0 < p := Nat.pos_of_mul_pos_right (by rw [hs]; decide : 0 < p*r)
  have hh : p*(r*12) = 72 := by rw [← mul_assoc,hs]; decide
  have hk : p*(r*9) = 54 := by rw [← mul_assoc,hs]; decide
  have hu : border (P^p) = f^6 := by rw [map_pow,h.first,← pow_mul,mul_comm,hs]
  refine ⟨?_,?_,by rw [hu,order_pow h.monic.ne_zero,hr],?_,
    ⟨t.bp,by decide,?_,?_,?_⟩,hb⟩
  · have ht := RatioMoment.of_table h.table (by have := h.left; omega)
      (by decide) h.source (by omega) (E' := r*48) (by omega) (F' := 336) rfl
      (by norm_num; omega) hp 1
    rwa [hh,pow_one,mul_one] at ht
  · have ht := (h.source.power 1).denominator hp
    rwa [hh,pow_one,mul_one] at ht
  · intro t ht
    have hl := Cover.two_orders h.monic.ne_zero ht
    rw [h.degree,hr] at hl
    rw [hu,order_pow h.monic.ne_zero]
    omega
  · simpa only [Nat.cast_one,one_mul,hk] using t.first.inward_power p
  · simpa only [Nat.cast_one,one_mul] using t.second
  exact ⟨α^p,β,pow_ne_zero p ha,hc,by rw [← hk,t.first.focus_power,mul_pow,map_pow],rfl⟩

open Opposite

def choices (r k : ℕ) : Bool :=
  (Cluster.live r 7 12 3 12 0 1 9).all fun t =>
    decide (t.a = 1 ∧ (t.b = 1 ∧ t.d = 3 ∧ t.e = 2 ∨
      t.b = 2 ∧ t.d = 15 ∧ t.e = 5 ∧ r = 2) ∧
      (t.zero = k ∨ k ∈ t.orders) ∧ (t.zero ≤ 1 ∨ t.zero = k)) &&
    t.orders.all fun i => decide (i ≤ 1 ∨ i = k)

theorem extract (h : Data r 7 12 3 12 5 P Q R f J)
    (hr : f.rootMultiplicity 0 = 9) (hs : p*r = 6) (hk : 1 < k)
    (ht : Sieve.gridEnd r 7 12 3 0 1 9 = false) (hc : choices r k = true) :
    ∃ (U V : Plane K) (g : K[X]) (j : K) (b d e : ℕ),
      Block r p d e k U V g j ∧ Parent b (P^p) Q (U^p) V ∧
        (b = 1 ∧ d = 3 ∧ e = 2 ∨ b = 2 ∧ d = 15 ∧ e = 5 ∧ r = 2) := by
  have ch := h.at_zero hr (by decide)
  obtain ⟨U,V,a,b,d,e,path,ch',t,u,he|⟨hlt,H,g,hm⟩⟩ := ch.resolve
  · exact absurd (ch'.gridEnd t u he (grid_one _) (grid_one _)) (by simp [ht])
  obtain ⟨T,ho,hT⟩ := Cluster.split ch' (n := 12) (fun _ _ hv _ => hv)
    (grid_one _) (grid_one _) t u hlt g hm
  have hh := List.all_eq_true.mp hc _ hT
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨rfl,hb,hz,hh⟩,hl⟩ := hh
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t t.bp
  obtain ⟨α,β,J,hα,hβ,hf⟩ := ch.split_coordinates t u g
  refine ⟨_,_,_,_,b,d,e,⟨hf,hs,hk,?_,?_⟩,parent h hr hs (by omega) t hα hβ,hb⟩
  · rcases hz with hz|hz
    · exact ⟨0,ho.order_zero.trans hz⟩
    obtain ⟨x,_,hx⟩ := Cluster.realize (g.col_ne t.bp) ho hz
    exact ⟨x,(GD.unit_order (g.col_ne t.bp) x).trans hx⟩
  intro x
  by_cases h₀ : x = 0
  · rw [h₀,ho.order_zero]; exact hh
  rw [ho.order h₀]
  by_cases h₁ : T.rootMultiplicity (x^b) ≤ 1
  · exact .inl h₁
  exact of_decide_eq_true (List.all_eq_true.mp hl _ ((masses_mem T).mpr
    ⟨_,(GD.root_mem ho.ne).mpr (by omega : 0 < T.rootMultiplicity (x^b)),rfl⟩))

end J2.NineSeven
