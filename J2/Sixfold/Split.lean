module

public import J2.Cluster.Tree
public import J2.Poles.Translate
public import J2.OneForty.Edge

/-! # Sixfold column at (14,5). The three possible first splits. -/

@[expose] public section
noncomputable section

namespace J2.Sixfold
open Residue Opposite Cluster
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q U V : Plane K}

omit [IsAlgClosed K] in
theorem pair {f L : Polynomial K} {n : ℕ} (hf : f ≠ 0)
    (ho : Orbits (GD.unitLeading f) L 1 n) (hl : masses L = [3,3]) :
    ∃ z w, z ≠ w ∧ f.rootMultiplicity z = 3 ∧ f.rootMultiplicity w = 3 := by
  have hh : 1 < L.roots.toFinset.card := by
    simpa [masses] using (show 1 < (masses L).length by rw [hl]; decide)
  obtain ⟨z,hz,w,hw,hne⟩ := Finset.one_lt_card.mp hh
  have he (x : K) (hx : x ∈ L.roots.toFinset) : f.rootMultiplicity x = 3 := by
    have hx' : x ≠ 0 := by
      intro h₀
      subst x
      exact ho.nz ((Polynomial.mem_roots ho.ne).mp (Multiset.mem_toFinset.mp hx))
    rw [← GD.unit_order hf,ho.order hx',pow_one]
    have ht := (masses_mem L).mpr ⟨x,hx,rfl⟩
    simpa [hl] using ht
  exact ⟨z,w,hne,he z hz,he w hw⟩

abbrev child (a b e : ℕ) (z : K) (P : Plane K) :=
  centerFace (inward a b) (-((a:ℤ)*(e*6:ℕ))) 1 z P

def Cases (U V : Plane K) : Prop :=
  (Tie U V 2 3 6 1 1 ∧ ∃ z : K,
    Chart (child 1 1 2 z U) (child 1 1 3 z V) 2 3 8 4 5) ∨
  (Tie U V 2 3 6 2 1 ∧ ∃ z w : K, z ≠ w ∧
    Chart (child 2 1 2 z U) (child 2 1 3 z V) 2 3 2 3 3 ∧
    Chart (child 2 1 2 w U) (child 2 1 3 w V) 2 3 2 3 3) ∨
  (Tie U V 2 3 6 11 5 ∧
    Chart (child 11 5 2 0 U) (child 11 5 3 0 V) 2 3 4 14 1 ∧ ∃ z : K, z ≠ 0 ∧
    Chart (child 11 5 2 z U) (child 11 5 3 z V) 2 3 4 14 1)

theorem casesOf (h : Chart P Q 2 3 14 5 6) :
    ∃ U V, Shifts 2 3 5 6 P Q U V ∧ Cases U V := by
  obtain ⟨U,V,a,b,d,e,path,h',t,u,he|⟨hlt,H,hH,hm⟩⟩ := h.resolve
  · exact absurd (h'.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  have hn : Parent U 2 14 14 := fun _ _ h _ => h
  obtain ⟨L,ho,hc⟩ := Cluster.split h' hn (grid_one _) (grid_one _) t u hlt hH hm
  have eq : live 2 3 14 5 14 0 1 6 =
      [⟨1,1,8,4,5,[1]⟩, ⟨1,1,8,4,1,[5]⟩, ⟨1,1,8,4,0,[5,1]⟩,
       ⟨2,1,2,3,3,[3]⟩, ⟨2,1,2,3,0,[3,3]⟩, ⟨11,5,4,14,1,[1]⟩] := by decide +kernel
  simp only [eq,List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hc
  refine ⟨U,V,path,?_⟩
  have hn' := hH.col_ne t.bp
  rcases hc with ⟨rfl,rfl,rfl,rfl,h₀,_⟩|⟨rfl,rfl,rfl,rfl,_,hl⟩|
    ⟨rfl,rfl,rfl,rfl,_,hl⟩|⟨rfl,rfl,rfl,rfl,h₀,hl⟩|⟨rfl,rfl,rfl,rfl,_,hl⟩|
    ⟨rfl,rfl,rfl,rfl,h₀,hl⟩
  · exact .inl ⟨t,0,h'.child t u hH 0 h₀ (by decide)⟩
  · obtain ⟨z,_,hz⟩ := Cluster.realize hn' ho (show 5 ∈ masses L by simp [hl])
    exact .inl ⟨t,z,h'.child t u hH z hz (by decide)⟩
  · obtain ⟨z,_,hz⟩ := Cluster.realize hn' ho (show 5 ∈ masses L by simp [hl])
    exact .inl ⟨t,z,h'.child t u hH z hz (by decide)⟩
  · obtain ⟨z,hz,hz'⟩ := Cluster.realize hn' ho (show 3 ∈ masses L by simp [hl])
    exact .inr (.inl ⟨t,z,0,hz,h'.child t u hH z hz' (by decide),h'.child t u hH 0 h₀ (by decide)⟩)
  · obtain ⟨z,w,hne,hz,hw⟩ := pair hn' ho hl
    exact .inr (.inl ⟨t,z,w,hne,h'.child t u hH z hz (by decide),h'.child t u hH w hw (by decide)⟩)
  · obtain ⟨z,hz,hz'⟩ := Cluster.realize hn' ho (show 1 ∈ masses L by simp [hl])
    exact .inr (.inr ⟨t,h'.child t u hH 0 h₀ (by decide),z,hz,h'.child t u hH z hz' (by decide)⟩)

end J2.Sixfold
