module

public import J2.Twenty375.Input
public import J2.Twenty375.Choices
public import J2.Poles.NestedSplit

/-! # The integral split and transport of the corrected cubic -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v u γ α β x₀ x₁ : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}

variable {g : K[X]}

open CommonRow

private theorem exp_corr (a b : K) :
    Expansion 2 3 (fun d (P Q : Plane K) => correction d P Q a b) := by
  have he := Expansion.sub (u := 0) (v := 0) (k := 6)
    (Expansion.sub (r := 2) (s := 3) (u := 1) (v := 0) (k := 4)
      Expansion.base (by decide) rfl (-a)) (by decide) rfl (-b)
  simpa only [correction,map_neg,neg_mul,sub_neg_eq_add,pow_zero,pow_one,mul_one,
    ← mul_assoc,show ∀ n : ℕ, 4*n = n*4 from fun n => mul_comm _ _,
    show ∀ n : ℕ, 6*n = n*6 from fun n => mul_comm _ _] using he

theorem Fixed.hundred (h : Fixed P Q f z J a b) : x K^100 ∣ Q^2-P^3 := by
  obtain ⟨_,hg⟩ := h.correction
  exact high_difference hg (by decide)

theorem Fixed.difference (h : Fixed P Q f z J a b) :
    x K^110 ∣ CommonRow.correction 25 P Q a b := by
  obtain ⟨_,hg⟩ := h.correction
  obtain ⟨S,he,_⟩ := hg.eq
  exact ⟨S,he⟩

structure Sites (g : K[X]) : Prop where
  some : ∃ t, g.rootMultiplicity t = 9
  orders : ∀ t, g.rootMultiplicity t = 9 ∨ g.rootMultiplicity t ≤ 1

private theorem Fixed.raw [CharZero K] [IsAlgClosed K] (h : Fixed P Q f z J a b)
    (h₁ : Bound (inward 1 1) (center z P) (-40))
    (h₂ : Bound (inward 1 1) (center z Q) (-60))
    (hc : Column 2 3 5 22 (focus 1 1 40 (center z P)) (focus 1 1 60 (center z Q)) g)
    (hd : g.natDegree = 20) :
    x K^22 ∣ CommonRow.correction 5 (focus 1 1 40 (center z P)) (focus 1 1 60 (center z Q)) a b := by
  have hp : Column 2 3 25 121 P Q f :=
    ⟨by decide,by decide,by decide,h.monic.ne_zero,⟨z,by rw [h.large]; decide,
      by rw [h.large,h.degree]; decide⟩,⟨1,one_ne_zero,by rw [map_one,one_mul,h.first]⟩,
      ⟨1,one_ne_zero,by rw [map_one,one_mul,h.second]⟩,J,h.jn,h.equation⟩
  obtain ⟨p,he⟩ := h.correction
  have ef := exp_corr a b
  obtain ⟨l,G,eg⟩ := hc.exists_first ef
  have hh := transport (a := 1) (b := 1) (by decide) rfl h.large hd
    (ef.center he z) eg (ef.focus rfl h₁ h₂) (hp.law ef he) (hc.law ef eg)
  have hl : l = 22 := by omega
  subst l
  obtain ⟨S,hs,_⟩ := eg.eq
  exact ⟨S,hs⟩

structure Next (P Q : Plane K) (g : K[X]) (J : K) : Prop
    extends Face 2 3 5 3 20 P Q g J, Sites g where
  leftDeg : Bound (axis 0) P 10
  rightDeg : Bound (axis 0) Q 15
  side : Bound (dir (-1) 1) P 40
  corrected : ∃ a b, x K^22 ∣ CommonRow.correction 5 P Q a b

def chart (z : K) := (zoom 1 1).comp (center z)

@[simp] theorem chart_x (z : K) : chart z (x K) = x K := by simp [chart,zoom,center]

@[simp] theorem chart_C (z a : K) : chart z (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [chart,zoom,center]

structure Link (P Q U V : Plane K) (z α β : K) : Prop where
  an : α ≠ 0
  bn : β ≠ 0
  first : MvPolynomial.C α*chart z P = x K^40*U
  second : MvPolynomial.C β*chart z Q = x K^60*V

private theorem scaled (hp : border (MvPolynomial.C α*P) = g^2)
    (hq : border (MvPolynomial.C β*Q) = g^3) (hn : g ≠ 0)
    (hd : x K^22 ∣ CommonRow.correction 5 P Q a b) :
    ∃ u v, x K^22 ∣ CommonRow.correction 5 (MvPolynomial.C α*P) (MvPolynomial.C β*Q) u v := by
  obtain ⟨R,hR⟩ := hd
  have hh := congrArg border hR
  simp [correction] at hh
  rw [map_mul,border_C] at hp hq
  have he : α^3 = β^2 := by
    apply C_injective (R := K)
    apply mul_right_cancel₀ (pow_ne_zero 3 (show border P ≠ 0 from
      fun hz => pow_ne_zero _ hn (by rw [← hp,hz,mul_zero])))
    rw [map_pow,map_pow,← mul_pow,hp,← sub_eq_zero.mp hh,← mul_pow,hq,← pow_mul,← pow_mul]
  refine ⟨α^2*a,β^2*b,MvPolynomial.C (β^2)*R,?_⟩
  rw [mul_left_comm,← hR]
  simp only [correction,map_mul,map_pow]
  have et : (MvPolynomial.C α^3 : Plane K) = MvPolynomial.C β^2 := by rw [← map_pow,← map_pow,he]
  linear_combination (x K^(5*4)*P*MvPolynomial.C a-P^3)*et

private theorem side_bounds (a z : K)
    (h : Bound (dir 1 1) P (m:ℤ)) (hp : Bound (inward 1 1) (center z P) (-(k:ℤ)))
    (he : k+i = m) :
    Bound (axis 0) (MvPolynomial.C a*focus 1 1 k (center z P)) i ∧
    Bound (dir (-1) 1) (MvPolynomial.C a*focus 1 1 k (center z P)) k := by
  have hh : Level (dir 1 1) (center z P) m := by
    simpa only [center,Level,dir_one,mul_one] using
      h.subst (bound_x _ _) (bound_center (by decide) z)
  simpa [child,center] using
    And.intro (child_left (a := a) (z := 0) hp hh he) (child_right (a := a) (z := 0) hp)

private theorem chosen (w : Choice) (hw : w ∈ live 2 3 25 4 5 0 1 20) :
    (w.a = 1 ∧ w.b = 1 ∧ w.d = 5 ∧ w.e = 3 ∧
      (w.zero = 9 ∨ 9 ∈ w.orders) ∧ (w.zero = 9 ∨ w.zero ≤ 1)) ∧
    (w.orders.all fun t => decide (t = 9 ∨ t ≤ 1)) = true := by
  have hh := List.all_eq_true.mp Twenty375.choices w hw
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using hh

set_option maxHeartbeats 330000 in
theorem Fixed.next [CharZero K] [IsAlgClosed K] (h : Fixed P Q f z J a b) :
    ∃ U V g t α β, Next U V g t ∧ Link P Q U V z α β := by
  have hc := h.chart h.large (by decide)
  obtain ⟨U,V,i,j,d,e,path,h',t,u,ht|⟨hlt,H,s,hm⟩⟩ := hc.resolve
  · exact False.elim <| Bool.false_ne_true (not_grid.symm.trans (h'.gridEnd t u ht (grid_one _) (grid_one _)))
  have hp := parent_of_order (D := 25) (by decide : 0 < 2) h.monic.ne_zero h.first
    (dvd_of_eq h.small) z
  obtain ⟨L,ho,hL⟩ := Cluster.split h' (transfer hp path.border_eq.1)
    (grid_one _) (grid_one _) t u hlt s hm
  have hh := chosen _ hL
  clear hL
  obtain ⟨⟨rfl,rfl,rfl,rfl,hz,hh⟩,hl⟩ := hh
  obtain ⟨hu,hw⟩ := Sixfold.same path t (by decide)
  subst U V
  have hn := s.col_ne t.bp
  have hs : Sites (GD.unitLeading (col H)) := by
    constructor
    · rcases hz with hz|hz
      · exact ⟨0,ho.order_zero.trans hz⟩
      obtain ⟨x,_,hx⟩ := Cluster.realize hn ho hz
      exact ⟨x,(GD.unit_order hn x).trans hx⟩
    intro x
    by_cases he : x = 0
    · rwa [he,ho.order_zero]
    rw [ho.order he,pow_one]
    by_cases hx : 0 < L.rootMultiplicity x
    · exact of_decide_eq_true (List.all_eq_true.mp hl _ ((Opposite.masses_mem L).mpr
        ⟨x,(GD.root_mem ho.ne).mpr hx,rfl⟩))
    omega
  obtain ⟨w,hw⟩ := hs.some
  obtain ⟨hm',hd,h₁,h₂⟩ := s.normalized t
  have hsource := Cluster.source (a := 1) (b := 1) (d := 5) (e := 3) (k := 20) hc t u
  have hu := h.raw t.first t.second
    (g := GD.unitLeading (col H))
    ⟨hc.rp,u.dp,by decide,hm'.ne_zero,⟨w,by rw [hw]; decide,by rw [hw,hd]; decide⟩,
      h₁,h₂,hsource⟩ hd
  obtain ⟨α,β,l,ha,hb,hf⟩ := normalized_child hc t u s
  obtain ⟨h₃,h₄⟩ := side_bounds α z (m := 50) (i := 10) (k := 40) h.firstLevel t.first rfl
  have h₅ := (side_bounds β z (m := 75) (i := 15) (k := 60) h.secondLevel t.second rfl).1
  refine ⟨_,_,_,l,α,β,⟨hf,hs,h₃,h₅,h₄,scaled (α := α) (β := β) (g := GD.unitLeading (col H))
      (P := focus 1 1 40 (center z P)) (Q := focus 1 1 60 (center z Q)) hf.first hf.second hm'.ne_zero hu⟩,
    ha,hb,?_,?_⟩
  · have he : chart z P = x K^40*focus 1 1 40 (center z P) := zoom_eq (m := 40) t.first
    rw [he,mul_left_comm]
  · have he : chart z Q = x K^60*focus 1 1 60 (center z Q) := zoom_eq (m := 60) t.second
    rw [he,mul_left_comm]

end J2.Twenty375
