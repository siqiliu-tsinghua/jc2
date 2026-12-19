module

public import J2.TripleTwenty.Transfer
public import J2.Poles.NestedSplit
public import J2.Residue.ConjugatePair
public import J2.Path.Apply
public import J2.Cover.Recover

/-! # The zeroth and second tests at the twentyfold root exclude both diagrams -/

@[expose] public section
noncomputable section
namespace J2.TripleTwenty
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R : Plane K}
    {a b c u v z t J l x₁ x₂ x₃ : K} {f L S : K[X]}
variable [CharZero K] [IsAlgClosed K]

theorem resolve_twenty (h : Chart P Q 3 4 12 2 20) :
    ∃ (a b l : K) (F L : K[X]), Tie P Q 3 4 20 1 2 ∧ a ≠ 0 ∧ b ≠ 0 ∧
      Model (MvPolynomial.C a*focus 1 2 60 P) (MvPolynomial.C b*focus 1 2 80 Q) F L l := by
  obtain ⟨U,V,i,j,d,e,path,h',t,u,he|⟨hl,H,s,hm⟩⟩ := h.resolve
  · exact absurd (h'.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split h' (n := 12) (fun _ _ hv _ => hv)
    (grid_one _) (grid_one _) t u hl s hm
  have hh : (live 3 4 12 2 12 0 1 20).all (fun p =>
      decide (p.a = 1 ∧ p.b = 2 ∧ p.d = 4 ∧ p.e = 3 ∧ p.zero = 0 ∧
        (p.orders = [3,3,1,1,1,1] ∨ p.orders = [3,3,3,1]))) = true := by decide +kernel
  have hs := List.all_eq_true.mp hh _ hL
  simp only [decide_eq_true_eq] at hs
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hp⟩ := hs
  rw [h₀] at ho
  obtain ⟨hu,hw⟩ := Sixfold.same path t (by decide)
  subst U V
  obtain ⟨α,β,l,ha,hb,hf⟩ := normalized_child h t u s
  exact ⟨α,β,l,GD.unitLeading (col H),L,t,ha,hb,
    ⟨hf,ho,hp,(t.first.focus_character_of_dvd (u := 1) (E := 0) t.bp (by decide) (by decide)).scale _,
      (t.second.focus_character_of_dvd (u := 1) (E := 0) t.bp (by decide) (by decide)).scale _⟩⟩

namespace Input

variable (g : Input P Q R f J z)
include g

theorem end_forms (t : Tie (center z P) (center z Q) 3 4 20 1 2)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Model (MvPolynomial.C a*focus 1 2 60 (center z P))
      (MvPolynomial.C b*focus 1 2 80 (center z Q)) L S l) : False := by
  have hv (i d : ℕ) (hd : d ≤ 2) (hi : 48*72+(d+1)*36 < i*72+36*72)
      (hu : i ≤ 14) : Value (center z P) (y K^d*center z Q) 60 100 i 0 := by
    apply g.local_value hu
    apply MomentOrder.top_test g.table (by decide) (by decide) g.source (by decide)
      (E' := 252) rfl (F' := 336) rfl (by decide)
      (show (test z d).natDegree = d by simp [test,natDegree_pow]) ((monic_X_sub_C z).pow d) hi
    intro p hp j hj
    exact ⟨test z p,(monic_X_sub_C z).pow p,by simp [test,natDegree_pow],
      fun _ => g.early t ha hb h (by omega) hj⟩
  have h₀ := move (hv 13 0 (by decide) (by decide) (by decide)) t (j := 5) rfl (by decide) ha b
  have h₂ := move (hv 14 2 (by decide) (by decide) (by decide)) t (j := 5) rfl (by decide) ha b
  exact h.impossible (by simpa only [mul_zero,pow_zero,one_mul] using h₀) (by rwa [mul_zero] at h₂)

theorem impossible : False := by
  obtain ⟨a,b,l,F,L,t,ha,hb,h⟩ := resolve_twenty (g.chart g.site (by decide))
  exact g.end_forms t ha hb h

end Input

theorem exclude (g : Routed P Q H z 3 4 60 24 60 24 3 1 12 2 20 ⟨60,6,[]⟩) : False := by
  obtain ⟨_,_,_,_,h,_,_⟩ := Cover.full g.toBranch (γ := 4) rfl rfl
  obtain ⟨w,_,hw,_⟩ := Cover.orbit g.toBranch
  exact Input.impossible ⟨h,hw w rfl⟩

end J2.TripleTwenty
