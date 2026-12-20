module

public import J2.Fourteen392.Input
public import J2.Poles.NestedSplit
public import J2.Approx.Lift
public import J2.Residue.WeightedChild
public import J2.Residue.LevelZero

/-! # A twelvefold point and five vanishing moments -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Residue Poles Cluster CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G W R H : Plane K} {f L A B : K[X]} {a b z w J v t : K} {i j k l n m : ℕ}

theorem Column.select_twelve (h : Column 63 P Q f J) (hz : f.rootMultiplicity z = 12)
    (hi : i ≤ 4) :
    Value (center z P) (y K^i*(center z Q)^1) 36 1024 (16+i) 0 := by
  let A := (X-C z)^i
  have hg : Level (dir 1 1) (vertical A) i := by
    simpa [Level,A,natDegree_pow] using Approx.vertical_bound A
  have hv : AtIndex P (vertical A*Q) 42 1024 (16+i) 0 :=
    above_level (γ := 1) (n := i+56) h.hp (hg.mul h.hq)
      (by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero)
      (by rw [h.first,natDegree_pow,h.degree]) (by decide) (by decide) (by omega)
  obtain ⟨B,R,hb,hr⟩ := hv
  have he := hb.border_of_degree (by decide) (h.monic.pow 3) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.first])
  have ho : (border B).rootMultiplicity z = 36 := by
    rw [he,order_pow h.monic.ne_zero,hz]
  have hw : center z (vertical A) = y K^i := by
    rw [show A = (X-C z)^i from rfl,map_pow,map_sub,vertical_X,vertical_C,map_pow,map_sub,
      show center z (y K) = y K+MvPolynomial.C z from subst_y _ _,
      show center z (MvPolynomial.C z) = MvPolynomial.C z from subst_C _ _ _,add_sub_cancel_right]
  rw [pow_one,← hw,← map_mul,← hr]
  apply hb.select_custom ho (by omega) (by omega) (by omega)
  intro t ht ht' v hv
  rw [he,order_pow h.monic.ne_zero] at hv ht'
  have hh := Cover.two_orders h.monic.ne_zero ht
  rw [h.degree,hz] at hh
  obtain ⟨_,_,hr,h₀,hv⟩ := hv
  by_contra hn
  have hs := hr.power_weight ht' h₀ (by omega) (hv.trans_ne hn)
    ((h.source.multiple (vertical A)).centered t) (by omega)
  have := mul_le_mul_of_nonneg_right (show (↑(3*14:ℕ):ℤ)+↑(16+i:ℕ)-↑(4*14:ℕ) ≤ 6 by omega)
    (Int.natCast_nonneg (3*f.rootMultiplicity t))
  omega

structure Twelve (P Q : Plane K) (f : K[X]) (J : K) : Prop extends
    Face 3 4 2 5 12 P Q f J where
  width : Bound (dir (-1) 1) P 36
  widthQ : Bound (dir (-1) 1) Q 48
  orders : ∀ z, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 4
  single : ∃ z, f.rootMultiplicity z = 1
  direct : ∀ i ≤ 4, AtIndex P (y K^i*Q) 36 160 3 0

theorem Column.twelve (h : Column 63 P Q f J) (hz : f.rootMultiplicity z = 12) :
    ∃ U V : Plane K, ∃ L J, Twelve U V L J := by
  obtain ⟨U,V,H,a,b,d,e,L,path,g,t,c,s,ho,hl⟩ :=
    h.index.choices hz (h.chart hz (by decide)) (h.parent z) (by decide +kernel)
  have ht : ((live 3 4 14 6 2 0 1 12).filter (compatible 3 4 14 63)).all (fun p =>
      decide (p.a = 1 ∧ p.b = 1 ∧ p.d = 2 ∧ p.e = 5 ∧ (p.zero ≤ 1 ∨ p.zero = 4) ∧
        1 ∈ p.orders) && p.orders.all (fun m => decide (m = 1 ∨ m = 4))) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp ht _ hl
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨rfl,rfl,rfl,rfl,h₀,h₁⟩,ha⟩ := hc
  obtain ⟨hu,hw⟩ := Sixfold.same path t (by decide)
  subst U V
  obtain ⟨α,β,J',hα,_,hf⟩ := normalized_child g t c s
  refine ⟨_,_,_,_,hf,?_,?_,?_,?_,?_⟩
  · exact (Cluster.top t.first t.bp g.first.ne).bound.C_mul _
  · exact (Cluster.top t.second t.bp g.second.ne).bound.C_mul _
  · intro w
    by_cases hn : w = 0
    · rwa [hn,ho.order_zero]
    rw [ho.order hn,pow_one]
    by_contra! he
    have hh := of_decide_eq_true (List.all_eq_true.mp ha _ ((Opposite.masses_mem L).mpr
      ⟨w,(GD.root_mem ho.ne).mpr (by omega),rfl⟩))
    omega
  · obtain ⟨w,_,hw⟩ := Cluster.realize (s.col_ne t.bp) ho h₁
    exact ⟨w,(GD.unit_order (s.col_ne t.bp) w).trans hw⟩
  intro i hi
  have hv := (h.select_twelve hz hi).weighted_child (j := 3) (M := 160) (by decide)
    t.ap t.bp t.first t.second (by omega) (by omega)
  simpa only [pow_one] using hv.normalize_child hα β


end J2.Fourteen392
