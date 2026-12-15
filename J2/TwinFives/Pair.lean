module

public import J2.TwinFives.First

/-! # Reading all possible fivefold signals through a twofold cover -/

@[expose] public section
noncomputable section
namespace J2.TwinFives
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {A B T W : Plane K} {a b d e N M : ℕ}

structure Pair (P Q : Plane K) (a : ℕ) : Prop where
  tie : Tie P Q 2 3 10 a 2
  child : ∃ (α β J : K) (f L : K[X]), α ≠ 0 ∧ β ≠ 0 ∧
    Face 2 3 10 5 10 (MvPolynomial.C α*focus a 2 20 P)
      (MvPolynomial.C β*focus a 2 30 Q) f J ∧ Orbits f L 2 0 ∧ Opposite.masses L = [5]

theorem pair {D c : ℕ} (h : Chart P Q 2 3 D c 10) (hn : Parent P 2 D 2)
    (ht : Sieve.gridEnd 2 3 D c 0 1 10 = false)
    (hs : live 2 3 D c 2 0 1 10 = [⟨a,2,10,5,0,[5]⟩]) (ha : a ≤ 4) :
    ∃ z : K, (a = 1 → z = 0) ∧
      Pair (subst (x K) (shiftY 1 z) P) (subst (x K) (shiftY 1 z) Q) a := by
  obtain ⟨U,V,p,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by simp [ht])
  obtain ⟨L,ho,hL⟩ := Cluster.split g (transfer hn path.border_eq.1)
    (grid_one _) (grid_one _) t c hlt s hm
  rw [hs,List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  rw [h₀] at ho
  obtain ⟨α,β,J,hα,hβ,hf⟩ := normalized_child g t c s
  have hh : Pair U V p := ⟨t,α,β,J,_,_,hα,hβ,hf,ho,hl⟩
  by_cases he : p = 1
  · obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by omega)
    exact ⟨0,fun _ => rfl,by simpa [shiftY]⟩
  obtain ⟨z,rfl,rfl⟩ := Sixfold.linear path t ha
  exact ⟨z,fun h => (he h).elim,hh⟩

open scoped Classical in
theorem Pair.prior (h : Pair P Q a) (hv : Value P (G*Q) 20 384 i v)
    (hg : x K^d ∣ zoom a 2 G)
    (hi : 2*i+a*19 < d+a*30+12) (hn : a*20+(d+a*30+384) ≤ 2*384) :
    v = 0 := by
  obtain ⟨α,β,J,f,L,hα,hβ,hf,ho,hl⟩ := h.child
  by_contra hx
  rw [← pow_one Q] at hv
  obtain ⟨j,W,hj,hw⟩ := hv.power_child hx (by decide) h.tie.ap h.tie.bp
    h.tie.second h.tie.first hg (M := 384) (by rwa [mul_one])
  rw [pow_one] at hw
  have ht := hw.scale hα β
  rw [mul_left_comm (MvPolynomial.C β)] at ht
  obtain ⟨u,hu,hr⟩ := ht.root_sum (r := 2) (m := 10) (c := 1)
    (by simpa using hf.first) one_ne_zero hf.monic hf.degree (by decide) (by decide) (by omega)
  apply mul_ne_zero (div_ne_zero hβ hα) hx
  rw [← hu]
  apply Finset.sum_eq_zero
  intro t hh
  have hp := (GD.root_mem hf.monic.ne_zero).mp hh
  have ht : t ≠ 0 := by
    intro he
    rw [he,ho.order_zero] at hp
    omega
  have hm : f.rootMultiplicity t = 5 := by
    rw [ho.order ht] at hp ⊢
    have := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr hp,rfl⟩
    simpa [hl] using this
  obtain ⟨p,hp',_,hv⟩ := first (hf.chart hm (by decide))
  have hh := hr t ((rootMultiplicity_pos hf.monic.ne_zero).mp hp)
  rw [hm,map_mul (center t) W] at hh
  exact hv.prior (by omega : j < p) hh

theorem Pair.test (h : Pair P Q a) (ha : 2 ∣ a+1)
    (hv : ∀ j, 12 ≤ j → j ≤ 14 → ∃ q i, j ≡ q+1 [MOD 2] ∧
      j+(a*q+a*30) = 2*i+a*19 ∧ a*20+(a*q+a*30+384) ≤ 2*384 ∧
      Value P (y K^q*Q) 20 384 i 0) : False := by
  obtain ⟨α,β,J,f,L,hα,_,hf,ho,hl⟩ := h.child
  obtain ⟨z,hz,hm,hu⟩ := ho.one_class hl
  obtain ⟨j,hj,hj',hw⟩ := first (hf.chart hm (by decide))
  obtain ⟨q,i,he,hi,hn,hv⟩ := hv j hj hj'
  rw [← pow_one Q] at hv
  have ht := (hv.weighted_child (by decide) h.tie.ap h.tie.bp h.tie.first h.tie.second
    (j := j) (M := 384) (by rwa [mul_one]) (by rwa [mul_one])).normalize_child hα β
  rw [pow_one] at ht
  have hp := (h.tie.first.focus_character h.tie.bp ha (by decide)).scale α
  have hq := ((h.tie.second.focus_character h.tie.bp ha (by decide)).scale β).weight (by decide) q
  have hh := ht.recover hf.first hf.monic hf.degree (by decide) (by decide) (by omega)
    hp hq (by decide) (a := 1) (by decide) (by simpa using he) hz hm (by decide) (by
      intro t ht
      have hn : t ≠ 0 := by intro he; rw [he,zero_pow (by decide)] at ht; exact pow_ne_zero _ hz ht.symm
      rw [ho.order hn,ht,← ho.order hz,hm]) (by
      intro t hp hn
      have ht : t ≠ 0 := by intro he; rw [he,ho.order_zero] at hp; omega
      exact (hn (hu t ht hp)).elim)
  rw [map_mul (center z) (y K^q)] at hh
  exact hw.nonzero (by simp [border_center,hz]) hh

end J2.TwinFives
