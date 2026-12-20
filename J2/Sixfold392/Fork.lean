module

public import J2.Sixfold392.Input

/-! # The five conjugate simple roots and the fixed simple root -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

open Cluster

variable [CharZero K] [IsAlgClosed K]

theorem fixed (h : Chart P Q 6 7 4 14 1) {w : ℤ} (hp : Grid P 11 5 w) :
    Tie P Q 6 7 1 19 6 := by
  obtain ⟨U,V,path,_,t⟩ := h.forced (by decide +kernel) (by decide : Nat.Coprime 19 6) (by decide)
  cases path with
  | refl => exact t
  | @push A B F n z path t₀ _ H hz =>
    have hl := H.after t₀ hz t
    have hx : ∀ {U V}, Shifts 6 7 14 1 P Q U V → Chart U V 6 7 4 14 1 := by
      intro U V p
      induction p with
      | refl => exact h
      | push _ tie _ _ _ ih => exact ih.move tie.ap _
    have hdiv := (path.grid h hp).pure H hz h.rp h.kp (hx path).first.mem
    have := t₀.ap
    omega

structure Fork (P Q : Plane K) : Prop where
  tie : Tie P Q 6 7 6 11 5
  zero : Chart (child 11 5 6 0 P) (child 11 5 7 0 Q) 6 7 4 14 1
  other : ∃ z : K, z ≠ 0 ∧ Chart (child 11 5 6 z P) (child 11 5 7 z Q) 6 7 4 14 1

theorem Input.fork (h : Input 6 P Q a c d J) :
    ∃ t u : K, Fork (near a t u P) (near a t u Q) := by
  obtain ⟨U,V,i,j,m,n,path,h',t,k,he|⟨hlt,H,hH,hm⟩⟩ := h.chart.resolve
  · exact absurd (h'.gridEnd t k he (grid_one _) (grid_one _)) (by decide +kernel)
  have hn : Parent U 6 14 14 := fun _ _ h _ => h
  obtain ⟨L,ho,hc⟩ := Cluster.split h' hn (grid_one _) (grid_one _) t k hlt hH hm
  have eq : live 6 7 14 5 14 0 1 6 = [⟨11,5,4,14,1,[1]⟩] := by decide +kernel
  simp only [eq,List.mem_singleton,Choice.mk.injEq] at hc
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hc
  obtain ⟨z,hz,ht⟩ := Cluster.realize (hH.col_ne t.bp) ho
    (show 1 ∈ Opposite.masses L by simp [hl])
  obtain ⟨b,w,hU,hV⟩ := quadratic path t (by decide)
  rw [at_center] at hU hV
  refine ⟨b,w,?_⟩
  rw [← hU,← hV]
  exact ⟨t,h'.child t k hH 0 h₀ (by decide),z,hz,h'.child t k hH z ht (by decide)⟩


end J2.Sixfold392
