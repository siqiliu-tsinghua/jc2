module

public import J2.CommonRow.Compatible
public import J2.Poles.NestedSplit
public import J2.MomentOrder.Column

/-! # The triple on the outer face forces four simple lights at the integral split -/

@[expose] public section
noncomputable section
namespace J2.FourLights
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p z a b l : K}
    {f g L : K[X]} {D c m n i j q k N : ℕ}

open CommonRow Opposite

/-- The twelve roots have one octuple centre and four distinct simple ones. -/
structure Site (P Q : Plane K) (f : K[X]) (J : K) : Prop extends Face 2 3 6 4 12 P Q f J where
  root : f.rootMultiplicity 0 = 8
  lights : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1

def HasSite (P Q : Plane K) := ∃ f J, Site P Q f J

omit [CharZero K] [IsAlgClosed K] in
theorem stable : Stable (HasSite (K := K)) := by
  rintro P Q i z hi ⟨f,J,h⟩
  exact ⟨_,_,h.toFace.shear z hi,h.root,h.lights⟩

/-- A split of slope one third would require an even multiplicity at
each root of the initial face. The triple rules this out. -/
theorem options {a b d e n : ℕ} {xs : List ℕ} (hi : i = 85 ∨ 18 ∣ i*3)
    (h : (⟨a,b,d,e,n,xs⟩ : Choice) ∈ (live 2 3 18 5 3 0 1 12).filter
      (compatible 2 3 18 i)) :
    a = 1 ∧ b = 1 ∧ d = 6 ∧ e = 4 ∧ (n = 8 ∨ 8 ∈ xs) ∧ (n ≤ 1 ∨ 12 < n+8) ∧
      xs.all (fun j => decide (j ≤ 1 ∨ 12 < j+8)) = true := by
  have ht : live 2 3 18 5 3 0 1 12 =
      [⟨1,1,6,4,8,[1,1,1,1]⟩,⟨1,1,6,4,1,[8,1,1,1]⟩,⟨1,1,6,4,0,[8,1,1,1,1]⟩,
       ⟨1,3,42,14,6,[2]⟩,⟨1,3,42,14,0,[4]⟩] := by decide +kernel
  obtain ⟨hm,hc⟩ := List.mem_filter.mp h
  simp only [ht,List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · decide
  · decide
  · decide
  all_goals
    have hl : ¬ Sieve.gridEnd 2 3 42 14 0 1 4 = true := by decide +kernel
    have hg : ¬ Sieve.gridEnd 2 3 42 14 0 1 6 = true := by decide +kernel
    simp only [compatible,Bool.and_eq_true,decide_eq_true_eq,List.all_cons] at hc
    by_cases he : i*42/18 = 196
    · norm_num [he,hl,hg] at hc
    simp only [show (2+3)*42-14 = 196 from rfl,ite_eq_right he,decide_eq_true_eq] at hc
    omega

theorem opening (h : Face 2 3 18 5 18 P Q f J) (hr : f.rootMultiplicity 0 = 12)
    (hn : Parent P 2 18 3) : Nested P Q 24 36 HasSite := by
  obtain ⟨i,hi⟩ := CommonRow.index h (z := 0) (by rw [hr];decide) (by rw [hr];decide)
  have hd : i = 85 ∨ 18 ∣ i*3 := by
    rcases hi.bound.eq_or_lt with he|he
    · exact .inl he
    refine .inr (hn 18 i (dvd_mul_left _ _) ?_)
    intro z
    rw [h.first,order_pow h.monic.ne_zero]
    have hv := hi.dvd he z
    exact_mod_cast (show 2*18 ∣ i*(2*f.rootMultiplicity z) by
      rw [mul_left_comm];exact Nat.mul_dvd_mul_left 2 hv)
  have g := h.at_zero hr (by decide)
  have hh := hi.choices hr (n := 3) (by simpa [center] using g)
    (by simpa [center] using hn) (by decide +kernel)
  simp only [center,map_zero,add_zero,subst_id] at hh
  obtain ⟨U,V,H,a,b,d,e,L,path,g',t,u,s,ho,hL⟩ := hh
  obtain ⟨rfl,rfl,rfl,rfl,hz,hv,hl⟩ := options hd hL
  obtain ⟨hu,hw⟩ := Sixfold.same path t (by decide)
  subst U V
  have hp : Bound (inward 1 1) P (-24) := by simpa using t.first
  have hq : Bound (inward 1 1) Q (-36) := by simpa using t.second
  obtain ⟨α,β,J,hα,_,hf⟩ := normalized_child g t u s
  let f := GD.unitLeading (col H)
  obtain ⟨z,hz⟩ : ∃ z : K, f.rootMultiplicity z = 8 := by
    rcases hz with hz|hz
    · exact ⟨0,ho.order_zero.trans hz⟩
    obtain ⟨x,_,hx⟩ := Cluster.realize (s.col_ne t.bp) ho hz
    exact ⟨x,(GD.unit_order (s.col_ne t.bp) x).trans hx⟩
  refine ⟨hp,hq,α,β,z,hα,f.comp (X+C z),J,?_,?_,?_⟩
  · simpa only [child,center,map_mul,subst_C] using hf.translate z
  · rw [order_comp hf.monic.ne_zero (by simp),eval_add,eval_X,eval_C,zero_add,hz]
  intro x hx
  rw [order_comp hf.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
  have hw := Cover.two_orders hf.monic.ne_zero (show x+z ≠ z by simpa using hx)
  rw [hf.degree,hz] at hw
  by_cases hu : x+z = 0
  · rw [hu,ho.order_zero] at hw ⊢
    omega
  rw [ho.order hu,pow_one] at hw ⊢
  by_contra! h₁
  have hh' := of_decide_eq_true (List.all_eq_true.mp hl _ ((masses_mem L).mpr
    ⟨x+z,(GD.root_mem ho.ne).mpr (by omega),rfl⟩))
  omega

end J2.FourLights
