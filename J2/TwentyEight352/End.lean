module

public import J2.TwentyEight352.Transfer
public import J2.Poles.NestedSplit
public import J2.Residue.ConjugatePair
public import J2.Path.Apply

/-! # One quadratic test excludes both diagrams in degree (264,352) -/

@[expose] public section
noncomputable section
namespace J2.TwentyEight352
open Polynomial Residue Poles GD GD.Triples
open scoped Classical

open Cluster

variable {K : Type*} [Field K] {P Q H U V R : Plane K}
    {a b u v z t J l x₁ x₂ : K} {f L S : K[X]}
variable [CharZero K] [IsAlgClosed K]

namespace Input

variable (g : Input P Q R f J z)
include g

theorem end_forms (t : Tie (center z P) (center z Q) 3 4 28 1 4)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Model (MvPolynomial.C a*focus 1 4 84 (center z P))
      (MvPolynomial.C b*focus 1 4 112 (center z Q)) L S l) : False := by
  have hv : Value (center z P) (y K^2*center z Q) 84 100 9 0 := by
    apply g.local_value le_rfl
    apply MomentOrder.top_test g.table (by decide) (by decide) g.source (by decide)
      (E' := 264) rfl (F' := 352) rfl (by decide)
      (show (test z 2).natDegree = 2 by simp [test,natDegree_pow]) ((monic_X_sub_C z).pow 2)
      (by decide)
    intro p hp j hj
    exact ⟨test z p,(monic_X_sub_C z).pow p,by simp [test,natDegree_pow],
      fun _ => g.early t ha hb h hp hj⟩
  obtain ⟨_,_,h₂⟩ := (step t ha hb).descend hv (j := 5) (M := 40) rfl (by decide)
  exact h.impossible (by rwa [mul_zero] at h₂)

theorem impossible : False := by
  have h := g.chart g.site (by decide)
  obtain ⟨U,V,i,j,d,e,path,h',t,u,he|⟨hl,H,s,hm⟩⟩ := h.resolve
  · exact absurd (h'.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split h' (n := 32) (fun _ _ hv _ => hv.trans (Nat.mul_dvd_mul_left _ (by decide)))
    (grid_one _) (grid_one _) t u hl s hm
  have hh : (live 3 4 8 1 32 0 1 28).all (fun p =>
      decide (p.a = 1 ∧ p.b = 4 ∧ p.d = 4 ∧ p.e = 3 ∧ p.zero = 0 ∧
        (p.orders = [3,1,1,1,1] ∨ p.orders = [3,3,1]))) = true := by decide +kernel
  have hs := List.all_eq_true.mp hh _ hL
  simp only [decide_eq_true_eq] at hs
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hp⟩ := hs
  rw [h₀] at ho
  obtain ⟨hu,hw⟩ := Sixfold.same path t (by decide)
  subst U V
  obtain ⟨α,β,l,ha,hb,hf⟩ := normalized_child h t u s
  exact g.end_forms t ha hb (L := GD.unitLeading (col H)) (S := L) (l := l)
    ⟨hf,ho,hp,(t.first.focus_character_of_dvd (u := 3) (E := 0) t.bp (by decide) (by decide)).scale _,
      (t.second.focus_character_of_dvd (u := 3) (E := 0) t.bp (by decide) (by decide)).scale _⟩

end Input

theorem exclude (g : Routed P Q H z 3 4 56 32 56 32 2 1 8 1 28 ⟨56,8,[]⟩) : False := by
  obtain ⟨_,_,_,_,h,_,_⟩ := Cover.full g.toBranch (γ := 3) rfl rfl
  obtain ⟨w,_,hw,_⟩ := Cover.orbit g.toBranch
  exact Input.impossible ⟨h,hw w rfl⟩

end J2.TwentyEight352
