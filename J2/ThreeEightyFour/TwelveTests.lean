module

public import J2.ThreeEightyFour.TwelveOuter
import J2.Twenty375.Pull
import J2.Residue.ReadZoom
import J2.Residue.ScaleZero

/-! # The ranges of polynomial tests at odd indices -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {A : K[X]} {k d m : ℕ}

theorem Attached.test (h : Attached P Q) (ho : OddGap P 3)
    (hk : k = 2 ∨ k = 3) (ho' : k = 3 → OddGap P 5)
    (hd : d*k ≤ 9) (hi : 2*d < n) (hi' : 17+n+m < 24+d*k) :
    ∃ L : K[X], ∀ A : K[X], A.natDegree ≤ m →
      AtIndex P (testWeight A L d*Q) 24 128 (4+n) 0 := by
  obtain ⟨U,V,f,J,z,a,b,g,hp,hq,hz,h₀,t,ha,_,rfl,rfl⟩ := h.parent
  obtain ⟨hl,W,L,hw,he,l,r⟩ := choose_mask g hz h₀ hp t.first (zoom_eq t.first)
    (unscale ha ho) hk (fun hh => unscale ha (ho' hh))
  refine ⟨L,?_⟩
  intro A hA
  let G := Twenty375.pull z A.natDegree (vertical A)
  have hg : Level (dir 1 1) G A.natDegree := by
    simpa [Level] using Twenty375.pull_bound (Twenty375.vbound A).2
      (i := 0) (Twenty375.vbound A).1 z
  have hg' : zoom 1 1 (center z G) = x K^A.natDegree*vertical A :=
    Twenty375.pull_chart (Twenty375.vbound A).2 z
  have hv := outside g hz h₀ hl hp hq hg hw l r hd (i := 17+n+A.natDegree) (by omega) (by omega)
  have hh := hv.zoom_to (n := A.natDegree+36) (j := 4+n) (M := 128)
    (W := testWeight A L d*focus 1 1 36 (center z V)) (by decide) (by decide : 0 < 1)
    (by decide : 0 < 1) t.first (by
      rw [map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,hg',he,zoom_eq t.second,pow_add,
        testWeight,focus]
      ring_nf) (by omega) (by omega)
  rw [mul_left_comm (testWeight A L d)]
  exact hh.scale_zero ha b

def Tests (P Q : Plane K) (n m : ℕ) : Prop :=
  ∃ L : K[X], ∃ d : ℕ, ∀ A : K[X], A.natDegree ≤ m →
    AtIndex P (testWeight A L d*Q) 24 128 (4+n) 0

theorem Column.tests (h : Column P Q f J) (a : Attached P Q)
    (hi : (n = 1 ∨ n = 3) ∧ m = 5 ∨ (n = 5 ∨ n = 7) ∧ m = 7)
    (ho : OddGap P n) : Tests P Q n m := by
  rcases hi with ⟨h'|h',rfl⟩|⟨h'|h',rfl⟩ <;> subst n
  · exact ⟨0,0,fun A hA => by simpa [testWeight] using h.vanish A 5 (by decide) (by omega)⟩
  · obtain ⟨L,hL⟩ := a.test (d := 1) (m := 5) (n := 3) ho (k := 2) (.inl rfl)
      (by intro;omega) (by decide) (by decide) (by decide)
    exact ⟨L,1,hL⟩
  · obtain ⟨L,hL⟩ := a.test (d := 2) (m := 7) (n := 5) (ho.before (by decide)) (k := 3)
      (.inr rfl) (fun _ => ho) (by decide) (by decide) (by decide)
    exact ⟨L,2,hL⟩
  obtain ⟨L,hL⟩ := a.test (d := 3) (m := 7) (n := 7) (ho.before (by decide)) (k := 3)
    (.inr rfl) (fun _ => ho.before (by decide)) (by decide) (by decide) (by decide)
  exact ⟨L,3,hL⟩

open scoped Classical

structure Moments (s : Finset K) (R : K[X]) (u : K → K) (m : ℕ) : Prop where
  nz : ∀ z ∈ s, u z ≠ 0
  eqn : ∀ A : K[X], A.natDegree ≤ m → ∑ z ∈ s, u z*(derivative (A*R)).eval z = 0

theorem Column.moments (h : Column P Q f J) (a : Attached P Q) (hc : (group f 3).card = 4)
    (hi : (n = 1 ∨ n = 3) ∧ m = 5 ∨ (n = 5 ∨ n = 7) ∧ m = 7)
    (ho : OddGap P n) {R : K[X]} (hr : Flow n f (coeffX P n) R) :
    ∃ u : K → K, Moments (group f 3) R u m := by
  obtain ⟨L,d,ht⟩ := h.tests a hi ho
  have hn : n%2 = 1 := by omega
  have hn' : n ≤ 7 := by omega
  choose! u hu hread using fun z hz => h.contribution (z := z) hz hn hn' ho hr
  refine ⟨u,hu,?_⟩
  intro A hA
  obtain ⟨g,hs,hw⟩ := (ht A hA).root_sum (r := 2) (m := 12) (c := 1)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree (by decide)
    (by decide) (by omega)
  have hs' : f.roots.toFinset = group f 3 := by
    ext z
    rw [GD.root_mem h.monic.ne_zero]
    by_cases hz : z ∈ group f 3
    · rw [(mem_group (by decide : 0 < 3)).mp hz]
      exact iff_of_true (by decide) hz
    have he : f.rootMultiplicity z = 0 := by
      rw [(h.four hc).1,order_pow (nodes_monic _).ne_zero,nodes_order]
      simp [hz]
    simp [he,hz]
  rw [hs'] at hs
  apply neg_eq_zero.mp
  rw [← Finset.sum_neg_distrib,← hs]
  refine Finset.sum_congr rfl ?_
  intro z hz
  have he := (mem_group (by decide : 0 < 3)).mp hz
  have hv := hw z ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
  rw [he] at hv
  rw [hread z hz A L d _ hv,neg_mul]

end J2.ThreeEightyFour.Twelve
