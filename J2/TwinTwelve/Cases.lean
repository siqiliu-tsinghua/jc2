module

public import J2.TwinTwelve.Frame
public import J2.TwinTwelve.Eight

/-! # Ten splits reduce to a pair of sixes and three later slopes -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open Polynomial Residue Cover Poles Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H : Plane K} {f : K[X]} {a b z J : K}

open scoped Classical
omit [IsAlgClosed K] in
theorem pair_six {f L : Polynomial K} {n : ℕ} (hf : f ≠ 0)
    (ho : Orbits (GD.unitLeading f) L 1 n) (hl : masses L = [6,6]) :
    ∃ z w, z ≠ w ∧ f.rootMultiplicity z = 6 ∧ f.rootMultiplicity w = 6 := by
  have hh : 1 < L.roots.toFinset.card := by
    simpa [masses] using (show 1 < (masses L).length by rw [hl]; decide)
  obtain ⟨z,hz,w,hw,hne⟩ := Finset.one_lt_card.mp hh
  have he (x : K) (hx : x ∈ L.roots.toFinset) : f.rootMultiplicity x = 6 := by
    have hx' : x ≠ 0 := by
      intro h₀
      subst x
      exact ho.nz ((Polynomial.mem_roots ho.ne).mp (Multiset.mem_toFinset.mp hx))
    rw [← GD.unit_order hf,ho.order hx',pow_one]
    have ht := (masses_mem L).mpr ⟨x,hx,rfl⟩
    simpa [hl] using ht
  exact ⟨z,w,hne,he z hz,he w hw⟩


omit [IsAlgClosed K] in
theorem only_seven {f L : Polynomial K} (hf : f ≠ 0)
    (ho : Orbits (GD.unitLeading f) L 1 (f.rootMultiplicity 0))
    (hd : f.natDegree = 12) (hz : f.rootMultiplicity z = 7)
    (h₀ : f.rootMultiplicity 0 ≤ 1 ∨ f.rootMultiplicity 0 = 7)
    (hm : ∀ m ∈ masses L, m = 1 ∨ m = 7) :
    ∀ y ≠ z, f.rootMultiplicity y ≤ 1 := by
  intro y hy
  have h := Cover.two_orders hf hy
  rw [hd,hz] at h
  by_cases he : y = 0
  · subst y
    omega
  have he' : f.rootMultiplicity y = L.rootMultiplicity y := by
    rw [← GD.unit_order hf,ho.order he,pow_one]
  by_cases hr : L.IsRoot y
  · have hh := hm _ ((masses_mem L).mpr
      ⟨y,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ho.ne).mpr hr),rfl⟩)
    omega
  rw [he',rootMultiplicity_eq_zero hr]
  decide

structure Halves (P Q H : Plane K) (z w : K) : Prop where
  tie : Tie P Q 2 3 12 1 1
  cut : Cut 2 3 28 5 12 1 1 16 4
  split : Split P Q H 2 3 12 1 1
  sep : z ≠ w
  first : (col H).rootMultiplicity z = 6
  second : (col H).rootMultiplicity w = 6

def Later (P Q : Plane K) (m n d e k : ℕ) : Prop :=
  ∃ U V H : Plane K, ∃ z, (n ≠ 1 → z = 0) ∧ Shifts 2 3 5 12 P Q U V ∧
    Chart U V 2 3 28 5 12 ∧ Tie U V 2 3 12 m n ∧ Cut 2 3 28 5 12 m n d e ∧
    Split U V H 2 3 12 m n ∧ (col H).rootMultiplicity z = k ∧
    (n = 1 → ∀ y ≠ z, (col H).rootMultiplicity y ≤ 1)

def Cases (P Q : Plane K) : Prop :=
  (∃ H z w, Halves P Q H z w) ∨ Later P Q 2 1 4 3 7 ∨
    Later P Q 15 7 16 20 5 ∨ Later P Q 25 11 8 30 1

set_option maxHeartbeats 700000 in
theorem Frame.cases (h : Frame P Q f a b J) : Cases (center a P) (center a Q) := by
  have hs := h.face.chart (h.roots _ rfl) (by decide)
  obtain ⟨U,V,i,j,d,e,path,c,t,u,he|⟨hlt,H,g,hm⟩⟩ := hs.resolve
  · exact absurd (c.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  have hn : Parent U 2 28 28 := fun _ _ h _ => h
  obtain ⟨L,ho,hl⟩ := Cluster.split c hn (grid_one _) (grid_one _) t u hlt g hm
  have eq : live 2 3 28 5 28 0 1 12 =
      [⟨1,1,16,4,8,[2,2]⟩,⟨1,1,16,4,6,[6]⟩,⟨1,1,16,4,2,[8,2]⟩,
       ⟨1,1,16,4,0,[6,6]⟩,⟨1,1,16,4,0,[8,2,2]⟩,⟨2,1,4,3,7,[1,1,1,1,1]⟩,
       ⟨2,1,4,3,1,[7,1,1,1,1]⟩,⟨2,1,4,3,0,[7,1,1,1,1,1]⟩,
       ⟨15,7,16,20,5,[1]⟩,⟨25,11,8,30,1,[1]⟩] := by decide +kernel
  simp only [eq,List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hl
  have hn' := g.col_ne t.bp
  have alt {l : ℕ} (hr : l ∈ masses L) := Cluster.realize hn' ho hr
  have hv := h.vanish.shifts (by decide) path
  rcases hl with ⟨rfl,rfl,rfl,rfl,h₀,hl⟩|⟨rfl,rfl,rfl,rfl,h₀,hl⟩|
      ⟨rfl,rfl,rfl,rfl,h₀,hl⟩|⟨rfl,rfl,rfl,rfl,_,hl⟩|⟨rfl,rfl,rfl,rfl,_,hl⟩|
      ⟨rfl,rfl,rfl,rfl,h₀,hl⟩|⟨rfl,rfl,rfl,rfl,h₀,hl⟩|⟨rfl,rfl,rfl,rfl,h₀,hl⟩|
      ⟨rfl,rfl,rfl,rfl,h₀,_⟩|⟨rfl,rfl,rfl,rfl,h₀,_⟩
  · obtain ⟨w,_,hw⟩ := alt (l := 2) (by simp [hl])
    exact (large c t u g h₀ ⟨w,hw⟩ hv).elim
  · obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
    obtain ⟨z,hz,h₁⟩ := alt (l := 6) (by simp [hl])
    exact .inl ⟨H,z,0,t,u,g,hz,h₁,h₀⟩
  · obtain ⟨z,_,hz⟩ := alt (l := 8) (by simp [hl])
    exact (large c t u g hz ⟨0,h₀⟩ hv).elim
  · obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
    obtain ⟨z,w,hne,hz,hw⟩ := pair_six hn' ho hl
    exact .inl ⟨H,z,w,t,u,g,hne,hz,hw⟩
  · obtain ⟨z,_,hz⟩ := alt (l := 8) (by simp [hl])
    obtain ⟨w,_,hw⟩ := alt (l := 2) (by simp [hl])
    exact (large c t u g hz ⟨w,hw⟩ hv).elim
  · exact .inr (.inl ⟨U,V,H,0,fun _ => rfl,path,c,t,u,g,h₀,
      fun _ => only_seven hn' ho (g.degree t.bp) h₀ (.inr h₀) (by simp [hl])⟩)
  · obtain ⟨z,_,hz⟩ := alt (l := 7) (by simp [hl])
    exact .inr (.inl ⟨U,V,H,z,fun he => absurd rfl he,path,c,t,u,g,hz,
      fun _ => only_seven hn' ho (g.degree t.bp) hz (.inl (by omega)) (by simp [hl])⟩)
  · obtain ⟨z,_,hz⟩ := alt (l := 7) (by simp [hl])
    exact .inr (.inl ⟨U,V,H,z,fun he => absurd rfl he,path,c,t,u,g,hz,
      fun _ => only_seven hn' ho (g.degree t.bp) hz (.inl (by omega)) (by simp [hl])⟩)
  · exact .inr (.inr (.inl ⟨U,V,H,0,fun _ => rfl,path,c,t,u,g,h₀,by simp⟩))
  exact .inr (.inr (.inr ⟨U,V,H,0,fun _ => rfl,path,c,t,u,g,h₀,by simp⟩))

end J2.TwinTwelve
