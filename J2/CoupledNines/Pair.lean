module

public import J2.CoupledNines.Amplitudes
public import J2.Poles.TwoContributors

/-! # Incompatible residues of two ninth-order points with two light triples -/

@[expose] public section
noncomputable section
namespace J2.CoupledNines
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H R T U V W : Plane K} {f g F G L S : K[X]}
    {u v w z a b c d p q x y t J : K} {i j k m n : ℕ}

theorem Orders.small (h : Orders f b p q 9 3) (hf : f.Monic) (hd : f.natDegree = 24)
    (hz : z ≠ 0) (ht : z ≠ b) : f.rootMultiplicity z ≤ 3 := by
  by_cases hp : z = p
  · rw [hp,h.first]
  by_cases hq : z = q
  · rw [hq,h.second]
  have hn : ¬f.IsRoot z := by
    rw [h.factor hf hd]
    simp [IsRoot,hz,sub_ne_zero.mpr ht,sub_ne_zero.mpr hp,sub_ne_zero.mpr hq]
  rw [rootMultiplicity_eq_zero hn]
  decide

open scoped Classical

theorem positions [CharZero K] (ho : Orbits f L 1 9) (hl : Opposite.masses L = [9,3,3]) :
    ∃ b p q, Orders f b p q 9 3 := by
  obtain ⟨b,hb,hr⟩ := (Opposite.masses_mem L).mp (show 9 ∈ Opposite.masses L by simp [hl])
  let T := L.roots.toFinset.filter (fun w => L.rootMultiplicity w = 3)
  have hc : T.card = 2 := by
    have := Opposite.masses_sum L (fun i => if i = 3 then 1 else 0)
    rw [hl,Finset.sum_boole,Nat.cast_id] at this
    exact this.symm
  obtain ⟨p,q,hpq,he⟩ := Finset.card_eq_two.mp hc
  have hp := (Finset.mem_filter.mp (show p ∈ T by simp [he])).2
  have hq := (Finset.mem_filter.mp (show q ∈ T by simp [he])).2
  have hn (t : K) (ht : 0 < L.rootMultiplicity t) : t ≠ 0 :=
    fun h => by rw [h,rootMultiplicity_eq_zero ho.nz] at ht; omega
  have hb' := hn b (by omega)
  have hp' := hn p (by omega)
  have hq' := hn q (by omega)
  refine ⟨b,p,q,⟨hb',hp',hq',by rintro rfl; omega,by rintro rfl; omega,hpq⟩,
    ho.order_zero,?_,?_,?_⟩
  · rw [ho.order hb',pow_one,hr]
  · rw [ho.order hp',pow_one,hp]
  · rw [ho.order hq',pow_one,hq]

variable [CharZero K] [IsAlgClosed K]

theorem opposite (h : Face 2 3 12 3 24 P Q f J) (s : Orders f b p q 9 3)
    (hv : AtIndex P Q 48 180 13 0) :
    ∃ v : K, Value (center 0 P) (center 0 Q) 18 180 13 v ∧
      Value (center b P) (center b Q) 18 180 13 (-v) := by
  have hb := s.base
  have h₀ := s.zero
  have h₁ := s.other
  obtain ⟨w,hs,hw⟩ := AtIndex.root_sum (r := 2) (m := 24) hv
    (c := 1) (by rw [map_one,one_mul,h.first])
    one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  have hn := h.monic.ne_zero
  have ht : ∑ t ∈ ({b,0} : Finset K), w t = 0 := by
    refine Eq.trans (Finset.sum_subset ?_ ?_) hs
    · intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      apply (GD.root_mem hn).mpr
      rcases ht with rfl|rfl <;> omega
    intro t ht he
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at he
    have hh := (GD.root_mem hn).mp ht
    exact h.light_through hh (l := 3) (s.small h.monic h.degree he.2 he.1) (n := 13) (by decide)
      (by decide) (by decide) le_rfl (hw t ((rootMultiplicity_pos hn).mp hh))
  rw [Finset.sum_pair hb] at ht
  have hd (t : K) (he : f.rootMultiplicity t = 9) :
      Value (center t P) (center t Q) 18 180 13 (w t) := by
    have hu := hw t ((rootMultiplicity_pos hn).mp (by omega))
    rwa [he] at hu
  exact ⟨w 0,hd _ h₀,by rw [← eq_neg_of_add_eq_zero_left ht]; exact hd _ h₁⟩

theorem exclude (h : Face 2 3 12 3 24 P Q f J) (s : Orders f b p q 9 3)
    (hi : Index 2 3 12 57 P Q f 52) (hv : AtIndex P Q 48 180 13 0) : False := by
  obtain ⟨S,hS⟩ := h.clock
  have he := s.spacing h.monic h.degree hS
  obtain ⟨w,hw,hw'⟩ := opposite h s hv
  obtain ⟨F,G,e,t,l⟩ := hi.witness
  obtain ⟨x,hx,qx,ex⟩ := TwinNine.response approach h s.zero hi e t l hw
  obtain ⟨y,hy,qy,ey⟩ := TwinNine.response approach h s.other hi e t l hw'
  have hd := l.degree
  rw [h.degree] at hd
  obtain ⟨u,hu,hu₀,hu₁⟩ := s.amplitudes (by decide) (by decide) h.monic.ne_zero h.degree
  obtain ⟨v,hv,hv₀,hv₁⟩ := (s.companion l).amplitudes (by decide) (by decide) t.ne (by omega)
  rw [hu₀] at qx ex
  rw [hu₁] at qy ey
  rw [hv₀] at ex
  rw [hv₁] at ey
  exact separate h.jn hu hv (neg_ne_zero.mpr (mul_ne_zero s.left s.right))
    (mul_ne_zero (sub_ne_zero.mpr s.bp) (sub_ne_zero.mpr s.bq)) hx hy he qx qy ex ey

end J2.CoupledNines
