module

public import J2.TwoTen.Nine.Expansion
public import J2.Residue.TwoValues
public import J2.Residue.SingleSeries
public import J2.Cover.Masses
public import J2.Path.Apply
public import J2.Poles.Three
public import J2.Cover.Single

/-! # Opposing ninth-order signals from the fifteenth residue -/

@[expose] public section
noncomputable section
namespace J2.NinePair
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q H R U V : Plane K} {a b z v u J t : K}
    {f g L A B T : K[X]} {m n i j d : ℕ}
open scoped Classical

/-- The fifth coefficient at a terminal ninefold root, with its original
scale u, the common Jacobian J and the actual residue v. -/
def Signal (u J v : K) : Prop :=
  ∃ A B T : K[X], EndForm 2 3 9 2 A B u (2*J) ∧
    T.degree < 18 ∧ T.coeff 17 = v*A.coeff 18 ∧ A ∣ B-T

variable [CharZero K] [IsAlgClosed K]

namespace Mother
variable (h : Face 2 3 14 4 21 P Q f J)
include h

theorem signal (hz : f.rootMultiplicity z = 9) (hf : f = (X-C z)^9*g)
    (hv : Value (center z P) (center z Q) 18 120 15 v) : Signal (g.eval z) J v := by
  obtain ⟨A,B,T,form,hT,ht,hd⟩ := (h.chart hz (by decide)).contribution h.first h.second
    (h.centered z) (a := 3) (b := 2) (d := 1) (by decide +kernel)
    (by decide) rfl rfl (by decide) rfl (by decide) hf hv
  exact ⟨A,B,T,by simpa using form,by simpa using hT,ht,hd⟩

theorem mark (hr : AtIndex P Q 42 120 15 0) (ho : Orbits f L 1 m)
    (hc : ((Opposite.masses L).map (fun i => if 3 < i then 1 else 0 : ℕ → ℕ)).sum = 1 ∨
      Opposite.masses L = [9,9])
    (h₉ : ∀ i ∈ Opposite.masses L, i ≤ 3 ∨ i = 9)
    (h₀ : f.rootMultiplicity 0 ≤ 3) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ f.rootMultiplicity 0 = 3 ∧
      f.rootMultiplicity a = 9 ∧ f.rootMultiplicity b = 9 ∧
      ∃ v, Value (center a P) (center a Q) 18 120 15 v ∧
        Value (center b P) (center b Q) 18 120 15 (-v) := by
  obtain ⟨U,V,hw,hv⟩ := hr
  have hb := hw.border_of_degree (by decide) (h.monic.pow 2) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.first])
  obtain ⟨xs,hn,hl,hh,hs⟩ := Cover.large ho 3
  have hxs (a : K) (ha : a ∈ xs) : f.rootMultiplicity a = 9 := by
    obtain ⟨ht,hp⟩ := hh a ha
    exact (h₉ _ ht).resolve_left (by omega)
  rcases hc with hc|hc
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (hl.trans hc)
    have ha := hxs a (by simp)
    have ht := hw.select (z := a) (k := 18) (i := 15)
      (by rw [hb,order_pow h.monic.ne_zero,ha]) (by decide) (by decide) (by decide)
      h.source (by
        intro t ht _
        have hsmall : f.rootMultiplicity t ≤ 3 := by
          by_cases hz : t = 0
          · exact hz ▸ h₀
          exact hs _ hz (by simp [ht])
        rw [hb,order_pow h.monic.ne_zero]
        constructor <;> omega)
    rw [hv] at ht
    obtain ⟨g,hg,_⟩ := order_factor h.monic.ne_zero a
    rw [ha] at hg
    obtain ⟨A,B,T,form,hT,ht,hd⟩ := signal h ha hg ht
    exact (TwoTen.Nine.fifth form (by norm_num [h.jn]) (by simpa using hT) hd
      (by simpa using ht)).elim
  have hd := ho.total
  rw [h.degree,← Opposite.masses_total L,hc] at hd
  have hz : f.rootMultiplicity 0 = 3 := by rw [ho.order_zero]; simp at hd; omega
  rw [hc] at hl
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp (show xs.length = 2 from hl)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  have ha := hxs a (by simp)
  have hb' := hxs b (by simp)
  have hab : a ≠ b := by tauto
  refine ⟨a,b,by tauto,by tauto,hab,hz,ha,hb',?_⟩
  refine hw.opposing_of_bounds (r := 2) hb h.monic h.degree ha hb' hab ?_
    (by decide) (by decide) (by decide) (by decide) h.source hv
  intro t hta htb _
  have hsmall : f.rootMultiplicity t ≤ 3 := by
    by_cases ht : t = 0
    · exact ht ▸ h₀
    exact hs _ ht (by simp [hta,htb])
  constructor <;> omega

end Mother

/-- Both amplitudes are computed relative to the same monic column.
The light factor at zero contributes a cube to each local unit. -/
structure Pair (a b J v : K) : Prop where
  left : a ≠ 0
  right : b ≠ 0
  apart : a ≠ b
  source : J ≠ 0
  clock : ∃ S, Clock 4 14 (X^3*(X-C a)^9*(X-C b)^9) S 1
  first : Signal (a^3*(a-b)^9) J v
  second : Signal (b^3*(b-a)^9) J (-v)

theorem input {g m : ℕ} (q : Branch P Q H z g 2 3 91 21 5 1 14 4 9)
    (hc : Centered P Q 2 3 m 21 91) (hl : 85 ≤ m) (hh : m ≤ 112) :
    ∃ a b J v : K, Pair a b J v := by
  obtain ⟨T,ht⟩ := hc.toNormal.horizontal_data
  obtain ⟨U,V,B,R,J,h,hw,_,hv⟩ := single_series q ht (ht.only_center hc (by omega))
    (by decide) (N := 120) (by decide) (e := 19) rfl (w := 5) (by decide)
    (.inr ⟨by omega,by decide⟩)
  obtain ⟨L,κ,ho,hz⟩ := q.positions
  have hp := q.corners ho hz
  have hm : ((Sieve.Edge.mk 91 21 5 1 14 4 9).corners 2 3).all (fun t =>
      decide (((t.2.map (fun i => if 3 < i then 1 else 0 : ℕ → ℕ)).sum = 1 ∨
        t.2 = [9,9]) ∧ ∀ i ∈ t.2, i ≤ 3 ∨ i = 9)) = true := by decide +kernel
  have hx := of_decide_eq_true (List.all_eq_true.mp hm _ hp)
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 ≤ 3 := by
    have := (Cover.positive_zero q).2
    omega
  obtain ⟨a,b,ha,hb,hab,hh₀,h₁,h₂,v,hv₁,hv₂⟩ := Mother.mark h
    ⟨B,R,hw,hv 15 (by decide) (by decide)⟩ (q.column_positions ho) hx.1 hx.2 h₀
  have hf := three_exact h.monic h.degree ha hb hab hh₀ h₁ h₂
  refine ⟨a,b,J,v,ha,hb,hab,h.jn,hf ▸ h.clock,?_,?_⟩
  · have he := Mother.signal h h₁ (g := X^3*(X-C b)^9) (by rw [hf]; ring) hv₁
    simpa using he
  have he := Mother.signal h h₂ (g := X^3*(X-C a)^9) (by rw [hf]; ring) hv₂
  simpa using he

end J2.NinePair
