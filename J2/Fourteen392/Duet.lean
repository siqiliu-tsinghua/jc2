module

public import J2.Fourteen392.Window

/-! # 两处角展开共用的五条留数方程 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Residue Poles Cluster CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G W R H : Plane K} {f L A B : K[X]} {a b z w J v t : K} {i j k l n m : ℕ}


open ClockReduction
variable {u : Finset K}

open Orbit360
variable {E : Plane K} {F D N S M : K[X]} {c d s r η p e : K}

structure Duet (U V : Plane K) (u : Finset K) (S : K[X]) (J c : K) (v : K → K) : Prop where
  degree : S.natDegree ≤ 6
  left : Window U (sites u id) S J c 0
  right : Window V (sites u id) S J c 1
  simple : ∀ z ∈ u, 12*v z^3*((z*(z-1))^4*gap u id z)^4 = -J
  moment : ∀ i ≤ 4, entry U (4-i) 3 +
    ((∑ j ∈ Finset.range (i+1), (i.choose j:K)*entry V (4-j) 3) +
     ∑ z ∈ u, z^i*v z) = 0

omit [CharZero K] [IsAlgClosed K] in
theorem FourSites.slope (h : FourSites f 1 u) (hz : z ∈ u) :
    eval z (derivative f) = (z*(z-1))^4*gap u id z := by
  have he : (sites u id).eval z = 0 := sites_eval id hz
  have he' : eval z (derivative (sites u id)) = gap u id z := sites_derivative id hz
  rw [h.factor,derivative_mul,eval_add,eval_mul,eval_mul,he,mul_zero,zero_add,
    eval_pow,pair,eval_mul,eval_sub,eval_X,eval_C,he']

theorem Normal.duet (h : Normal P Q f J u c) : ∃ U V S v, Duet U V u S J c v := by
  obtain ⟨v,hv⟩ := h.trace
  obtain ⟨S,hs,hp⟩ := h.polynomial
  obtain ⟨U,hU,h₀⟩ := h.window hv (S := S) hp rfl (Or.inl rfl)
  obtain ⟨V,hV,h₁⟩ := h.window hv (S := S) hp rfl (Or.inr rfl)
  refine ⟨U,V,S,v 0,hs,hU,hV,fun z hz => ?_,fun i hi => ?_⟩
  · rw [← h.slope hz]
    exact hv.cube h.toTwelve (h.order _ hz)
  have he := hv.sum i hi
  rw [h.roots,Finset.sum_insert (by simp [h.nz]),Finset.sum_insert h.na,h₀ i hi,h₁ i hi] at he
  rw [Finset.sum_eq_single i] at he
  · simp only [Nat.sub_self,pow_zero,Nat.choose_self,Nat.cast_one,one_mul,one_pow] at he
    rw [← Finset.sum_congr (s₁ := u) rfl (fun z hz => hv.weight h.toTwelve (h.order z hz) hi)]
    exact he
  · intro j hj hj'
    rw [Finset.mem_range] at hj
    rw [zero_pow (by omega),zero_mul,zero_mul]
  simp

end J2.Fourteen392
