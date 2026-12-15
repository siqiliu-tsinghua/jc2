module

public import J2.Twelve.Sum
public import J2.Twelve.Paired

/-! # The ordinary second-order obstruction after the slope three halves -/

@[expose] public section
noncomputable section
namespace J2.Twelve
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}

open scoped Classical

theorem double (h : Face 2 3 4 5 12 P Q f J) (hz : f.rootMultiplicity z = 2)
    (hb : f = L^2) (hv : Value (center z P) (center z Q) 4 128 5 v) :
    v^3*(eval z (derivative L))^4 = -(3*J)/18 := by
  have hn : L ≠ 0 := fun h₀ => h.monic.ne_zero (by rw [hb,h₀]; simp)
  have ho : L.rootMultiplicity z = 1 := by rw [hb,order_pow hn] at hz; omega
  obtain ⟨g,hg,hg'⟩ := order_factor hn z
  rw [ho,pow_one] at hg
  have hf : f = (X-C z)^2*g^2 := by rw [hb,hg,mul_pow]
  obtain ⟨A,B,R,he,hd,hr,ht⟩ := (h.chart hz (by decide)).contribution
    h.first h.second (h.centered z) (a := 5) (b := 3) (d := 2)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hf hv
  have hh := he.double (by simp [hg']) hd hr ht
  have h₀ : eval z (derivative L) = g.eval z := by rw [hg]; simp [derivative_mul]
  rw [h₀]
  norm_num at hh
  linear_combination hh/9

theorem three_pairs (h : Face 2 3 4 5 12 P Q f J) (ho : Orbits f L 2 0)
    (hl : Opposite.masses L = [2,2,2]) (hp : Cover.Character 1 2 0 P)
    (hq : Cover.Character 1 2 0 Q) (hv : AtIndex P Q 24 128 5 0) : False := by
  obtain ⟨w,hs,hw⟩ := hv.root_sum (r := 2) (m := 12) (c := 1) (by rw [map_one,one_mul,h.first])
    one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  have hz (z : K) (hz : z ∈ f.roots.toFinset) : z ≠ 0 ∧ f.rootMultiplicity z = 2 :=
    ho.common_order (by simp [hl]) hz
  have ht (z : K) (ha : z ∈ f.roots.toFinset) : Value (center z P) (center z Q) 4 128 5 (w z) := by
    have hh := hw z ((mem_roots h.monic.ne_zero).mp (Multiset.mem_toFinset.mp ha))
    rw [(hz z ha).2] at hh
    exact hh
  obtain ⟨S,hS⟩ := h.clock
  apply no_cancellation hS ho h.monic hl (t := -(3*J)/18) (by simp [h.jn]) hs
  · intro z ha y hy he
    exact Cover.agree hp hq (by decide) (a := 1) (by decide) (by decide) (by decide)
      (by decide) (hz z ha).1 he (ht z ha) (ht y hy)
  exact fun B hb z ha => double h (hz z ha).2 hb (ht z ha)

theorem high (h : Chart P Q 2 3 20 4 12) (t : Tie P Q 2 3 12 3 2)
    (u : Cut 2 3 20 4 12 3 2 4 5) (s : Split P Q H 2 3 12 3 2)
    (ho : Orbits (GD.unitLeading (col H)) L 2 0) (hl : Opposite.masses L = [2,2,2])
    (hv : Value P Q 24 512 22 0) : False := by
  obtain ⟨a,b,J,ha,_,hc⟩ := normalized_child h t u s
  have hx := hv.next (by decide) t.ap t.bp t.first t.second (j := 5) (M := 128) rfl (by decide)
  exact three_pairs hc ho hl
    ((t.first.focus_character t.bp (by decide) (by decide)).scale a)
    ((t.second.focus_character t.bp (by decide) (by decide)).scale b)
    (hx.scale_zero ha b)

end J2.Twelve
