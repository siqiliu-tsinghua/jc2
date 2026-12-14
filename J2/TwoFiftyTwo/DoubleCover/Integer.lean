module

public import J2.TwoFiftyTwo.DoubleCover.Orbit
public import J2.TwoForty.Triple.Away
public import J2.Poles.Five
public import J2.Poles.EndForm
public import J2.TwoForty.Triple.Balance
public import J2.Residue.Descend

/-! # The integral splittings of the ninefold point -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.DoubleCover
open Polynomial Residue Poles Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
    {z : K} {L : Polynomial K} {a b d e j : ℕ}

/-- The two halves agree at index 24. -/
theorem twenty_four {J : K} (h : Branch P Q H z 84 2 3 63 21 7 2 21 5 9)
    {U V : Plane K} (g : Cover.Data 2 3 21 5 2 U V (GD.unitLeading (col H)) J) :
    ∃ w : K, w ≠ 0 ∧ Chart (center w U) (center w V) 2 3 21 5 9 ∧
      Value (center w U) (center w V) 18 512 24 0 := by
  obtain ⟨h₀,w,hn,hw,hw',hl⟩ := orbit h (by decide)
  have hU := TwoForty.First.character g.left
  have hV := TwoForty.First.character g.right
  obtain ⟨R,tab⟩ := table g.first_monic (by decide) (by decide : 0 < 1)
    (Cover.diag g.first) (Cover.diag g.second)
  have hv : entry R 24 (2*21-1) = 0 := by
    by_contra hh
    have := tab.numerator _ (MvPolynomial.mem_support_iff.mpr hh)
    rw [wt_dir,idx_left,idx_right] at this
    norm_num at this
  have hj : Source U V 42 63 5 := ⟨J,g.axis.equation⟩
  refine ⟨w,hn,g.chart hw (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide),Cover.orbit_zero (tab.forward 512) g.axis.first g.monic g.degree
    ((rootMultiplicity_pos g.monic.ne_zero).mp (by omega)) (by decide)
    hU hV (by decide) (a := 1) (by decide) (by decide) (by decide) (by decide) hn hw ?_ ?_ hv⟩
  · intro t ht
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with rfl|rfl
    · exact hw
    exact hw'
  intro t ht he v
  rintro ⟨_,_,hr,hb,hh⟩
  have := hl t (fun h => he (by rw [h])) (fun h => he (by rw [h,neg_sq]))
  by_contra hx
  have := hr.weight (by omega) hb (by decide : 24+2*(2*21) < 512)
    (hh.trans_ne hx) (hj.centered t) (by omega)
  omega

theorem five (h : Chart P Q 2 3 12 4 5) (hv : Value P Q 10 160 14 0) : False := by
  obtain ⟨U,V,path,h',t⟩ :=
    h.forced (by decide +kernel) (by decide : Nat.Coprime 7 3) rfl
  have ha := h'.first.column_degree t.ap t.bp t.first
  have hb := h'.second.column_degree t.ap t.bp t.second
  obtain ⟨J,hn,hj⟩ := h'.equation
  have he := t.end_eqn hj (d := 1) rfl (by decide) rfl
  obtain ⟨R,hr,he',hd⟩ := (hv.shifts (by decide) path).leading
    (by decide) t.ap t.bp t.first t.second rfl (by decide) ha
  apply NinetyNine.Eight.no_short_bound (m := 5) (l := 3) (by decide) (by decide)
    (by decide) ha hb (J := 3*J) (by simp [hn]) _ _ hd
  · simp only [Nat.cast_ofNat,Nat.cast_one,div_one] at he
    exact (by simpa [initialCol,mul_assoc,mul_left_comm,mul_comm] using he)
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rcases (show i = 9 ∨ 10 ≤ i by omega) with rfl|hl
    · exact he'.trans (zero_mul _)
    exact (degree_lt_iff_coeff_zero R 10).mp hr i hl

theorem integer (h : Chart P Q 2 3 21 5 9) (t : Tie P Q 2 3 9 1 1)
    (u : Cut 2 3 21 5 9 1 1 12 4) (s : Split P Q H 2 3 9 1 1)
    (hz : (col H).rootMultiplicity z = 5)
    (hs : ∀ w, 0 < (col H).rootMultiplicity w →
      (col H).rootMultiplicity w = 5 ∨ (col H).rootMultiplicity w ≤ 2)
    (hv : Value P Q 18 512 24 0) : False := by
  obtain ⟨B,R,hr,he⟩ := hv.next (by decide) t.ap t.bp t.first t.second
    (j := 14) (M := 160) rfl (by decide)
  obtain ⟨hm,hd,⟨α,ha,hp⟩,_⟩ := s.normalized t
  have hb := hr.border_of_degree (by decide) (hm.pow 2) (by rw [natDegree_pow,hd]) ha hp
  have hl := (GD.unit_order (s.col_ne t.bp) z).trans hz
  have ht := hr.select (show (border B).rootMultiplicity z = 10 by
    rw [hb,order_pow hm.ne_zero,hl]) (by decide) (by decide) (i := 14) (by decide)
    (h.focus_source t u) (by
      intro w hw hh
      have := Cover.two_orders hm.ne_zero hw
      rw [hb,order_pow hm.ne_zero,GD.unit_order (s.col_ne t.bp)] at hh ⊢
      rw [GD.unit_order (s.col_ne t.bp)] at this
      have := hs w (by omega)
      constructor <;> omega)
  rw [he] at ht
  exact five (h.child t u s z hz (by decide)) ht

theorem options {xs : List ℕ}
    (h : (⟨a,b,d,e,j,xs⟩ : Choice) ∈ live 2 3 21 5 9 0 1 9) :
    (a = 1 ∧ b = 1 ∧ d = 12 ∧ e = 4 ∧ 5 ∈ j::xs ∧
      ∀ i ∈ j::xs, i = 5 ∨ i ≤ 2) ∨
    (a = 9 ∧ b = 4 ∧ d = 3 ∧ e = 11 ∧ j = 1 ∧ xs = [1,1]) := by
  have hh : (live 2 3 21 5 9 0 1 9).all (fun p =>
    (decide (p.a = 1 ∧ p.b = 1 ∧ p.d = 12 ∧ p.e = 4 ∧ 5 ∈ p.zero::p.orders) &&
      (p.zero::p.orders).all (fun i => decide (i = 5 ∨ i ≤ 2))) ||
    decide (p.a = 9 ∧ p.b = 4 ∧ p.d = 3 ∧ p.e = 11 ∧ p.zero = 1 ∧
      p.orders = [1,1])) = true := by decide +kernel
  simpa only [Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,and_assoc]
    using List.all_eq_true.mp hh _ h

theorem ramified (h : Chart P Q 2 3 21 5 9) (hv : Value P Q 18 512 24 0) :
    ∃ U V H : Plane K, ∃ L : Polynomial K,
      Shifts 2 3 5 9 P Q U V ∧ Chart U V 2 3 21 5 9 ∧ Tie U V 2 3 9 9 4 ∧
      Cut 2 3 21 5 9 9 4 3 11 ∧ Split U V H 2 3 9 9 4 ∧
      Orbits (GD.unitLeading (col H)) L 4 1 ∧ masses L = [1,1] := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨ht,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t u ht s hm
  rcases options hl with ⟨rfl,rfl,rfl,rfl,h₁,h₂⟩ | ⟨rfl,rfl,rfl,rfl,h₀,h₁⟩
  · have hs := fun w hw => h₂ _ (TwoForty.First.member (s.col_ne t.bp) ho w hw)
    have hh := hv.shifts (by decide) path
    exfalso
    rcases List.mem_cons.mp h₁ with h₀|h₀
    · exact integer g t u s h₀.symm hs hh
    obtain ⟨w,_,hw⟩ := Cluster.realize (s.col_ne t.bp) ho h₀
    exact integer g t u s hw hs hh
  rw [h₀] at ho
  exact ⟨U,V,H,L,path,g,t,u,s,ho,h₁⟩

end J2.TwoFiftyTwo.DoubleCover
