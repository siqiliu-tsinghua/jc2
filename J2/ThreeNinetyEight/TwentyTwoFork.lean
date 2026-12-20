module

public import J2.ThreeNinetyEight.TwentyTwoColumn
public import J2.ThreeNinetyEight.FiveQuiet
public import J2.Residue.Multiplier
public import J2.Residue.ReadZoom
public import J2.Residue.Passage

/-! # The unique nonsimple child at index ninety-nine -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.TwentyTwo
open Polynomial Residue Poles MomentOrder CommonRow Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f L A B : K[X]} {i j k m n l p q d e r : ℕ}

open Opposite

structure Fork (P Q : Plane K) (z : K) (k p q d e : ℕ) (U V H : Plane K) : Prop where
  path : Shifts 2 3 9 k (center z P) (center z Q) U V
  chart : Chart U V 2 3 22 9 k
  tie : Tie U V 2 3 k p q
  cut : Cut 2 3 22 9 k p q d e
  split : Split U V H 2 3 k p q

abbrev SingleChild (P Q : Plane K) (z : K) (k p d e l : ℕ) :=
  ∃ (U V H : Plane K) (w : K), Fork P Q z k p 1 d e U V H ∧
    (GD.unitLeading (col H)).rootMultiplicity w = l

theorem four (h : Column P Q f J 99) (s : Size f) (hz : f.rootMultiplicity z = 4) :
    SingleChild P Q z 4 2 14 7 3 := by
  obtain ⟨U,V,H,p,q,d,e,L,path,c,t,u,sp,ho,hl⟩ := choices h s hz (.inl rfl)
  rw [show (live 2 3 22 9 2 0 1 4).filter (compatible 2 3 22 99) =
    [⟨2,1,14,7,3,[1]⟩,⟨2,1,14,7,1,[3]⟩,⟨2,1,14,7,0,[3,1]⟩] by decide +kernel] at hl
  have ht : p = 2 ∧ q = 1 ∧ d = 14 ∧ e = 7 ∧
      (3 = (col H).rootMultiplicity 0 ∨ 3 ∈ masses L) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hl
    rcases hl with ⟨rfl,rfl,rfl,rfl,h₀,hs⟩|⟨rfl,rfl,rfl,rfl,h₀,hs⟩|⟨rfl,rfl,rfl,rfl,h₀,hs⟩ <;>
      simp [hs,h₀]
  obtain ⟨rfl,rfl,rfl,rfl,hm⟩ := ht
  obtain ⟨w,hw⟩ := position ho hm
  exact ⟨U,V,H,w,⟨path,c,t,u,sp⟩,hw⟩

theorem six (h : Column P Q f J 99) (s : Size f) (hz : f.rootMultiplicity z = 6) :
    SingleChild P Q z 6 1 16 8 5 := by
  obtain ⟨U,V,H,p,q,d,e,L,path,c,t,u,sp,ho,hl⟩ := choices h s hz (.inr rfl)
  rw [show (live 2 3 22 9 2 0 1 6).filter (compatible 2 3 22 99) =
    [⟨1,1,16,8,5,[1]⟩,⟨1,1,16,8,1,[5]⟩,⟨1,1,16,8,0,[5,1]⟩] by decide +kernel] at hl
  have ht : p = 1 ∧ q = 1 ∧ d = 16 ∧ e = 8 ∧
      (5 = (col H).rootMultiplicity 0 ∨ 5 ∈ masses L) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hl
    rcases hl with ⟨rfl,rfl,rfl,rfl,h₀,hs⟩|⟨rfl,rfl,rfl,rfl,h₀,hs⟩|⟨rfl,rfl,rfl,rfl,h₀,hs⟩ <;>
      simp [hs,h₀]
  obtain ⟨rfl,rfl,rfl,rfl,hm⟩ := ht
  obtain ⟨w,hw⟩ := position ho hm
  exact ⟨U,V,H,w,⟨path,c,t,u,sp⟩,hw⟩

namespace Fork
variable (g : Fork P Q z k p q d e U V H)
include g

omit [IsAlgClosed K] in
theorem child (hz : (GD.unitLeading (col H)).rootMultiplicity w = l) (hl : d < e*l) :
    Chart (center w (focus p q (2*k) U)) (center w (focus p q (3*k) V)) 2 3 d e l := by
  rw [GD.unit_order (g.split.col_ne g.tie.bp)] at hz
  exact g.chart.child g.tie g.cut g.split w hz hl

omit [IsAlgClosed K] [CharZero K] in
theorem order (hv : AtIndex (focus p q (2*k) U) W (2*k) 256 i v) :
    ∃ B R, Piece (focus p q (2*k) U) W B R (2*k) 256 ∧ entry R i (2*k-1) = v ∧
      ∀ t, (border B).rootMultiplicity t = 2*(GD.unitLeading (col H)).rootMultiplicity t := by
  obtain ⟨B,R,hr,he⟩ := hv
  obtain ⟨hm,hd,⟨a,ha,hp⟩,_⟩ := g.split.normalized g.tie
  have hn := mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero 2 hm.ne_zero)
  refine ⟨B,R,hr,he,fun t => ?_⟩
  rw [hr.full_order (by decide) (by rw [hp];exact hn)
    (by rw [hp,natDegree_C_mul ha,natDegree_pow,hd]) t,hp,rootMultiplicity_mul hn,
    rootMultiplicity_C,zero_add,order_pow hm.ne_zero]

theorem select (hz : (GD.unitLeading (col H)).rootMultiplicity w = l) (hk : k = l+1)
    (hl : 0 < l) (hc : e ≤ d) (hi : i < 2*d) (hd : d ≤ 32)
    (hv : AtIndex (focus p q (2*k) U) (W*focus p q (3*k) V) (2*k) 256 i v) :
    Value (center w (focus p q (2*k) U)) (center w (W*focus p q (3*k) V)) (2*l) 256 i v := by
  obtain ⟨B,R,hr,he,ho⟩ := g.order hv
  obtain ⟨hm,hD,_⟩ := g.split.normalized g.tie
  rw [← he]
  apply hr.select_power (by rw [ho,hz]) (by omega) (by omega) (by omega)
    ((g.chart.focus_source g.tie g.cut).multiple _)
  intro t ht hp
  have := Cover.two_orders hm.ne_zero ht
  have ht' : (border B).rootMultiplicity t = 2 := by rw [ho] at hp ⊢; omega
  rw [ht']
  push_cast
  omega

end Fork

end J2.ThreeNinetyEight.TwentyTwo
