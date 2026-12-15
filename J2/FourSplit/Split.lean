module

public import J2.UnitChart.Delay
public import J2.TwoForty.Triple.Away

/-! # The forced ramified split of the degree-eight column -/

@[expose] public section
noncomputable section
namespace J2.FourSplit
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q U V G : Plane K}
  {A B C' : Polynomial K} {i j d : ℕ} {z v : K}
variable [CharZero K] [IsAlgClosed K]

/-- Once translated to the actual split, each of its two children is a
double root of the primitive column and has terminal slope 5/3. -/
structure Four (U V : Plane K) : Prop where
  tie : Tie U V 2 3 4 9 2
  early : ∀ {G : Plane K} {i : ℕ} {v : K}, i < 5 →
    AtIndex (focus 9 2 8 U) (G*focus 9 2 12 V) 8 100 i v → v = 0

theorem split (h : UnitChart P Q 2 3 20 7 4) :
    ∃ U V, Shifts 2 3 7 4 P Q U V ∧ Four U V := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨hlt,H,f,hm⟩⟩ := h.resolve
  · exact absurd (u.terminal he (g.critical t u he) g.bound (by decide)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := g.split t u hlt f hm
  have hlist : UnitChart.possible 2 3 20 7 4 = [⟨9,2,4,5,0,[2]⟩] := by decide +kernel
  simp only [hlist,List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  refine ⟨_,_,path,t,?_⟩
  intro G i v hi hv
  apply g.after_split t u f hv (by omega)
  intro z m hp he
  subst m
  have hz := TwoForty.First.member (f.col_ne t.bp) ho z hp
  simp only [hl,h₀,List.mem_cons,List.not_mem_nil,or_false] at hz
  rw [hz.resolve_left hp.ne']
  exact ⟨by decide,5,3,by decide +kernel,by decide,by decide,by omega,by decide⟩

end J2.FourSplit
