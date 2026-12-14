module

public import J2.ThreeCycle.Stage
public import J2.Cluster.Unique
public import J2.Cluster.Normalized

/-! # The unique split of a sixfold centre at slope 7/3 -/

@[expose] public section
noncomputable section
namespace J2.ThreeCycle
open Polynomial Residue

open Cluster GD Opposite
open OneThirtyTwo (two_orbits)
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {L : Polynomial K} {J p q : K}

theorem separable (hf : col H ≠ 0) (h₀ : (col H).rootMultiplicity 0 = 0)
    (ho : Orbits (unitLeading (col H)) L 3 0) (hl : masses L = [1,1]) :
    (col H).Separable := by
  classical
  apply (nodup_roots_iff_of_splits hf (IsAlgClosed.splits _)).mp
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  rw [count_roots]
  by_cases hz : z = 0
  · subst z; omega
  rw [← unit_order hf,ho.order hz]
  by_contra! hn
  have ht := (masses_mem L).mpr ⟨_,(root_mem ho.ne).mpr (by omega : 0 < L.rootMultiplicity (z^3)),
    rfl⟩
  simp [hl] at ht
  omega

/-- The two coefficients of a sixfold point splitting into two cubic
orbits. The slope numerator can change without changing the terminal law. -/
theorem split_law {D e a N i j : ℕ} (h : Chart P Q 2 3 D e 6) (t : Tie P Q 2 3 6 a 3)
    (c : Cut 2 3 D e 6 a 3 3 5) (g : Split P Q H 2 3 6 a 3)
    (hs : (col H).Separable)
    (hJ : J ≠ 0) (hj : localJac (↑(2*D:ℕ)) (↑(3*D:ℕ)) P Q = MvPolynomial.C J*x K^(5*D-e))
    (hi : 5+a*18 = 3*i+a*11) (hj' : 20+a*54 = 3*j+a*11) (hN : 66*a+120 ≤ 3*N)
    (hx : Value P Q 12 N i p) (hy : Value P (Q^3) 12 N j q) : Law J p q := by
  obtain ⟨S,hS,_⟩ := h.clock t c g
  obtain ⟨u,v,δ,hu,hw,hd,huv,he,hf⟩ := two_orbits hS (g.degree t.bp) hs (by
    intro i h₀ h₃ h₆
    by_contra hn
    have hm := g.column_class t.coprime hn
    have hl := Polynomial.le_natDegree_of_ne_zero hn
    rw [g.degree t.bp] at hl
    unfold Nat.ModEq at hm
    omega)
  rw [hf] at hs
  obtain ⟨α,β,ha,hb,hp,hq⟩ := g.powers
  have h₁ := hx.next (by decide) t.ap t.bp t.first t.second (j := 5) (M := 120)
    hi (by omega)
  have h₂ := hy.next_power (by decide) t.ap t.bp t.second t.first (j := 20) (M := 120)
    hj' (by omega)
  have hc : 3 ∣ a+2 := by have := c.source; omega
  refine stage hu hw huv he rfl hs.of_mul_right ?_ ?_ (mul_ne_zero ha (pow_ne_zero 2 hd))
    (mul_ne_zero hb (pow_ne_zero 3 hd)) hJ ?_ ?_ (t.first.focus_character t.bp hc
      (by decide)) (t.second.focus_character t.bp hc (by decide)) h₁ h₂
  · rw [focus,t.first.border_reindex]
    change col _ = _
    rw [show face _ _ _ = _ from hp,map_mul,map_pow,col_C,hf,mul_pow,map_mul,map_pow,mul_assoc]
  · rw [focus,t.second.border_reindex]
    change col _ = _
    rw [show face _ _ _ = _ from hq,map_mul,map_pow,col_C,hf,mul_pow,map_mul,map_pow,mul_assoc]
  · have he' := inward_source t.first t.second hj
    rw [c.external,c.external] at he'
    have hn : -((a:ℤ)*↑(2*6:ℕ)) + -((a:ℤ)*↑(3*6:ℕ)) + a +
        ↑(3:ℕ)*↑(5*D-e:ℕ) = 10 := by
      have := c.weight
      have := c.source
      have := h.bound
      omega
    rw [hn] at he'
    simpa [focus] using he'
  · intro z hz
    have hz' : (col H).rootMultiplicity z = 1 := by
      rw [hf,rootMultiplicity_mul (hf ▸ g.col_ne t.bp),rootMultiplicity_C,zero_add,hz]
    exact h.child t c g z hz' (by decide)

theorem split_stage (h : Chart P Q 2 3 15 4 6) (t : Tie P Q 2 3 6 7 3)
    (c : Cut 2 3 15 4 6 7 3 3 5) (g : Split P Q H 2 3 6 7 3)
    (hs : (col H).Separable)
    (hJ : J ≠ 0) (hj : localJac (↑(2*15:ℕ)) (↑(3*15:ℕ)) P Q = MvPolynomial.C J*x K^71)
    (hx : Value P Q 12 240 18 p) (hy : Value P (Q^3) 12 240 107 q) : Law J p q := by
  exact split_law h t c g hs hJ hj rfl rfl (by decide) hx hy

theorem six (h : Chart P Q 2 3 15 4 6) (hn : Parent P 2 15 3)
    (hJ : J ≠ 0) (hj : localJac (↑(2*15:ℕ)) (↑(3*15:ℕ)) P Q = MvPolynomial.C J*x K^71)
    (hx : Value P Q 12 240 18 p) (hy : Value P (Q^3) 12 240 107 q) : Law J p q := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (transfer hn path.border_eq.1)
    (grid_one _) (grid_one _) t c hlt s hm
  have hs : live 2 3 15 4 3 0 1 6 = [⟨7,3,3,5,0,[1,1]⟩] := by decide +kernel
  rw [hs,List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  rw [h₀] at ho
  exact split_stage g t c s (separable (s.col_ne t.bp) h₀ ho hl) hJ (path.keep hj)
    (hx.shifts (by decide) path) (hy.power_shifts (by decide) path)

end J2.ThreeCycle
