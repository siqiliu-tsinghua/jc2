module

public import J2.DoubleSix.Mother
public import J2.DoubleSix.Collect

/-! # A single index from the fixed double root restricts the first split -/

@[expose] public section
noncomputable section
namespace J2.DoubleSix
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}
variable [CharZero K] [IsAlgClosed K]

open Opposite

structure Integral (P Q H : Plane K) (z w : K) : Prop where
  chart : Chart P Q 2 3 18 7 6
  tie : Tie P Q 2 3 6 1 1
  cut : Cut 2 3 18 7 6 1 1 12 6
  split : Split P Q H 2 3 6 1 1
  ne : z ≠ w
  one : (col H).rootMultiplicity z = 3
  two : (col H).rootMultiplicity w = 3

structure Half (P Q H : Plane K) (z : K) : Prop where
  chart : Chart P Q 2 3 18 7 6
  tie : Tie P Q 2 3 6 5 2
  cut : Cut 2 3 18 7 6 5 2 6 9
  split : Split P Q H 2 3 6 5 2
  nz : z ≠ 0
  one : (col H).rootMultiplicity z = 3
  two : (col H).rootMultiplicity (-z) = 3

theorem opening (h : Chart P Q 2 3 18 7 6) (hn : Parent P 2 18 2) :
    (∃ H z w, Integral P Q H z w) ∨
    (∃ α β H z, Half (Residue.slide α β P) (Residue.slide α β Q) H z) := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (transfer hn path.border_eq.1)
    (grid_one _) (grid_one _) t c hlt s hm
  have ht : live 2 3 18 7 2 0 1 6 =
      [⟨1,1,12,6,3,[3]⟩,⟨1,1,12,6,0,[3,3]⟩,⟨5,2,6,9,0,[3]⟩] := by decide +kernel
  simp only [ht,List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hL
  have hh := s.col_ne t.bp
  rcases hL with ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ | ⟨rfl,rfl,rfl,rfl,_,hl⟩ |
    ⟨rfl,rfl,rfl,rfl,_,hl⟩
  · obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
    obtain ⟨z,hz,hr⟩ := Cluster.realize hh ho (show 3 ∈ masses L by simp [hl])
    exact .inl ⟨H,z,0,g,t,c,s,hz,hr,h₀⟩
  · obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
    obtain ⟨z,w,he,hz,hw⟩ := Sixfold.pair hh ho hl
    exact .inl ⟨H,z,w,g,t,c,s,he,hz,hw⟩
  obtain ⟨z,hz,hr⟩ := Cluster.realize hh ho (show 3 ∈ masses L by simp [hl])
  have hr' : (col H).rootMultiplicity (-z) = 3 := by
    rw [← GD.unit_order hh,ho.order (neg_ne_zero.mpr hz),neg_sq,← ho.order hz,
      GD.unit_order hh,hr]
  obtain ⟨α,β,_,rfl,rfl⟩ := path.short h (grid_one _) t (by decide)
  exact .inr ⟨α,β,H,z,g,t,c,s,hz,hr,hr'⟩

end J2.DoubleSix
