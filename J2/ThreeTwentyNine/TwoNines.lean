module

public import J2.ThreeTwentyNine.Nines
public import J2.CoupledNines.Resolved
public import J2.Cover.Masses

/-! # Single and double ninth-order positions in the horizontal column of size 84 -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyNine
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b l : K}
    {f g L : K[X]} {D c m n i j k N : ℕ}


omit [CharZero K] [IsAlgClosed K] in
theorem shorten (h : AtIndex P Q m N i z) (hn : n ≤ N) : AtIndex P Q m n i z := by
  obtain ⟨B,R,h,he⟩ := h
  obtain ⟨V,A,S,T,hc,hp,hq⟩ := h.data
  obtain ⟨U,hu⟩ := pow_dvd_pow (x K) hn
  rw [hu,mul_assoc (x K^n)] at hp hq
  exact ⟨B,R,⟨h.monic,h.low,V,A,_,_,hc,hp,hq⟩,he⟩

theorem twoNines (h : Face 2 3 12 3 24 P Q f J) (hr : AtIndex P Q 48 180 13 0)
    (ho : Orbits f L 1 m) (hl : Opposite.masses L = [9,9,3]) : False := by
  classical
  let T := L.roots.toFinset.filter (fun w => L.rootMultiplicity w = 9)
  have hc : T.card = 2 := by
    have := Opposite.masses_sum L (fun i => if i = 9 then 1 else 0)
    rw [hl,Finset.sum_boole,Nat.cast_id] at this
    exact this.symm
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hc
  have ha := (Finset.mem_filter.mp (show a ∈ T by simp [he])).2
  have hb := (Finset.mem_filter.mp (show b ∈ T by simp [he])).2
  obtain ⟨q,_,hq⟩ := (Opposite.masses_mem L).mp (show 3 ∈ Opposite.masses L by simp [hl])
  have hn (t : K) (ht : 0 < L.rootMultiplicity t) : t ≠ 0 :=
    fun h => by rw [h,rootMultiplicity_eq_zero ho.nz] at ht; omega
  have ha' := hn a (by omega)
  have hb' := hn b (by omega)
  have hq' := hn q (by omega)
  have hd := ho.total
  rw [h.degree,← Opposite.masses_total L,hl] at hd
  have hm : m = 3 := by simp at hd; omega
  have ht (t : K) : (f.comp (X+C a)).rootMultiplicity (t-a) = f.rootMultiplicity t := by
    rw [order_comp h.monic.ne_zero (by simp)]
    simp
  apply CoupledNines.resolved (h.translate a) (b := b-a) (p := 0-a) (q := q-a)
  · refine ⟨⟨sub_ne_zero.mpr (Ne.symm hab),sub_ne_zero.mpr ha'.symm,
      sub_ne_zero.mpr (by rintro rfl; omega),fun h => hb' (sub_left_inj.mp h),
      fun h => by have := sub_left_inj.mp h; subst b; omega,
      fun h => hq'.symm (sub_left_inj.mp h)⟩,?_,?_,?_,?_⟩
    · rw [order_comp h.monic.ne_zero (by simp),eval_add,eval_X,zero_add,eval_C,ho.order ha',pow_one,ha]
    · rw [ht,ho.order hb',pow_one,hb]
    · rw [ht,ho.order_zero,hm]
    · rw [ht,ho.order hq',pow_one,hq]
  obtain ⟨B,R,hw,hz⟩ := hr
  exact ⟨_,_,hw.shift a,(shift_entry hw.low (by decide) a 13).trans hz⟩

theorem oneNine (h : Face 2 3 12 3 24 P Q f J) (hr : AtIndex P Q 48 180 13 0)
    (ho : Orbits f L 1 m) (hl : Opposite.masses L = [9,3,3,3,3]) : False := by
  obtain ⟨b,_,hb⟩ := (Opposite.masses_mem L).mp (show 9 ∈ Opposite.masses L by simp [hl])
  have hn : b ≠ 0 := by
    intro he
    rw [he,rootMultiplicity_eq_zero ho.nz] at hb
    omega
  have hd := ho.total
  rw [h.degree,← Opposite.masses_total L,hl] at hd
  apply isolatedNine h (shorten hr (by decide)) (z := b) (by rw [ho.order hn,pow_one,hb])
  intro p hp
  by_cases hz : p = 0
  · rw [hz,ho.order_zero]
    simp at hd
    omega
  obtain ⟨xs,_,hs,_,ht⟩ := Cover.large ho 4
  have hx : xs.length = 1 := by rw [hs,hl]; rfl
  obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp hx
  by_cases he : b = u
  · subst u
    exact ht p hz (by simp [hp])
  have := ht b hn (by simp [he])
  rw [ho.order hn,pow_one,hb] at this
  omega

end J2.ThreeTwentyNine
