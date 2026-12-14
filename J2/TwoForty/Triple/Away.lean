module

public import J2.OneNinetyTwo.Ramified
public import J2.Cluster.Normalized

/-! # The first nonzero residue at a conjugate fourfold cluster -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open Polynomial Residue Cluster Opposite

variable {K : Type*} [Field K] {P Q U V H : Plane K} {a b d e j : ℕ}
    {v : K} {L : Polynomial K}

theorem options {xs : List ℕ} (ht : (⟨a,b,d,e,j,xs⟩ : Choice) ∈ live 3 4 12 7 12 0 1 4) :
    (a = 1 ∧ b = 1 ∧ d = 8 ∧ e = 6 ∧
      (3 ∈ j::xs ∨ ∀ i ∈ j::xs, 0 < i → i = 2)) ∨
    (a = 2 ∧ b = 1 ∧ d = 4 ∧ e = 5 ∧ ∀ i ∈ j::xs, 0 < i → i = 2) ∨
    (a = 7 ∧ b = 3 ∧ d = 8 ∧ e = 14 ∧ j = 1 ∧ xs = [1]) ∨
    (a = 8 ∧ b = 3 ∧ d = 4 ∧ e = 13 ∧ j = 1 ∧ xs = [1]) := by
  have hh : live 3 4 12 7 12 0 1 4 = [
    ⟨1,1,8,6,3,[1]⟩,⟨1,1,8,6,2,[2]⟩,⟨1,1,8,6,1,[3]⟩,⟨1,1,8,6,0,[2,2]⟩,
    ⟨1,1,8,6,0,[3,1]⟩,⟨2,1,4,5,2,[2]⟩,⟨2,1,4,5,0,[2,2]⟩,
    ⟨7,3,8,14,1,[1]⟩,⟨8,3,4,13,1,[1]⟩] := by decide +kernel
  rw [hh] at ht
  simp only [List.mem_cons,Choice.mk.injEq,List.not_mem_nil,or_false] at ht
  rcases ht with h|h|h|h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ <;> simp

/-- The two splits surviving the first nonzero moment. -/
def Survives (P Q : Plane K) : Prop :=
  ∃ U V H : Plane K, Shifts 3 4 7 4 P Q U V ∧ Chart U V 3 4 12 7 4 ∧
    ((Tie U V 3 4 4 1 1 ∧ Cut 3 4 12 7 4 1 1 8 6 ∧ Split U V H 3 4 4 1 1 ∧
      ∃ z : K, (col H).rootMultiplicity z = 3) ∨
    (Tie U V 3 4 4 8 3 ∧ Cut 3 4 12 7 4 8 3 4 13 ∧ Split U V H 3 4 4 8 3 ∧
      (col H).rootMultiplicity 0 = 1 ∧
      ∃ L, Orbits (GD.unitLeading (col H)) L 3 ((col H).rootMultiplicity 0) ∧ masses L = [1]))

variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem member (hf : col H ≠ 0)
    (ho : Orbits (GD.unitLeading (col H)) L b ((col H).rootMultiplicity 0))
    (z : K) (hp : 0 < (col H).rootMultiplicity z) :
    (col H).rootMultiplicity z ∈ (col H).rootMultiplicity 0 :: masses L := by
  by_cases hz : z = 0
  · rw [hz]; exact List.mem_cons_self
  have he := ho.order hz
  rw [GD.unit_order hf] at he
  exact List.mem_cons_of_mem _ ((masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr (he ▸ hp),he.symm⟩)

theorem two_early (g : Chart P Q 3 4 8 6 2) (h : Value P Q 6 100 10 v) : v = 0 := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨ht,H,s,hm⟩⟩ := g.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨_,_,hl⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t u ht s hm
  rw [show live 3 4 8 6 2 0 1 2 = [⟨7,2,2,5,0,[1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,_,_,_,_⟩ := hl
  exact (h.shifts (by decide) path).early (by decide) t.ap t.bp t.first t.second
    (by decide) (by decide)

theorem survives (g : Chart P Q 3 4 12 7 4) (h : Value P Q 12 512 15 v)
    (hv : v ≠ 0) : Survives P Q := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨ht,H,s,hm⟩⟩ := g.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t u ht s hm
  have hx := h.shifts (by decide) path
  have hn := s.col_ne t.bp
  refine ⟨U,V,H,path,g,?_⟩
  rcases options hl with ⟨rfl,rfl,rfl,rfl,h₁|h₁⟩|⟨rfl,rfl,rfl,rfl,h₂⟩|
    ⟨rfl,rfl,rfl,rfl,h₃,h₄⟩|⟨rfl,rfl,rfl,rfl,h₃,h₄⟩
  · refine .inl ⟨t,u,s,?_⟩
    rcases List.mem_cons.mp h₁ with h₀ | h₀
    · exact ⟨0,h₀.symm⟩
    obtain ⟨z,_,hz⟩ := Cluster.realize hn ho h₀
    exact ⟨z,hz⟩
  · obtain ⟨z,w,m,hw,hp,hr,hy⟩ := hx.descend hv g.rp g.kp t s (j := 10) (M := 100)
      (by decide) (by decide) (by decide)
    have h₀ := h₁ _ (member hn ho z (by omega)) (by omega)
    have : m = 2 := hr.symm.trans h₀
    obtain rfl := this
    exact False.elim (hw (two_early (g.child t u s z hr (by decide)) hy))
  · obtain ⟨z,w,m,hw,hp,hr,hy⟩ := hx.descend hv g.rp g.kp t s (j := 5) (M := 100)
      (by decide) (by decide) (by decide)
    have h₀ := h₂ _ (member hn ho z (by omega)) (by omega)
    have : m = 2 := hr.symm.trans h₀
    obtain rfl := this
    exact False.elim (hw (OneNinetyTwo.after_half (g.child t u s z hr (by decide)) hy))
  · obtain ⟨z,w,m,hw,hp,hr,hy⟩ := hx.descend hv g.rp g.kp t s (j := 10) (M := 100)
      (by decide) (by decide) (by decide)
    have hh := member hn ho z (by omega)
    rw [h₃,h₄,hr] at hh
    have : m = 1 := by simpa using hh
    obtain rfl := this
    obtain ⟨_,_,p,_,t'⟩ := (g.child t u s z hr (by decide)).forced (a := 7) (b := 1)
      (by decide +kernel) (by decide) (by decide)
    exact False.elim (hw ((hy.shifts (by decide) p).early (by decide) t'.ap t'.bp
      t'.first t'.second (by decide) (by decide)))
  exact .inr ⟨t,u,s,h₃,L,ho,h₄⟩

end J2.TwoForty.First
