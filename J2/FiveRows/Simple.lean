module

public import J2.FiveRows.Raw
public import J2.FoldPlane.Fifth

/-! # A common square root on the first three rows for the three simple orbits -/

@[expose] public section
noncomputable section
namespace J2.FiveRows
open Polynomial Residue Poles Cluster Fold FoldPlane Sixteen

variable {K : Type*} [Field K]
    {P Q H U V G W R T E : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {b : K} {a d e k n m N : ℕ}
    {A B M : Plane K}

open Opposite

theorem seed_simple [IsAlgClosed K] (hm : L.Monic) (hb : b ≠ 0)
    (hl : masses L = [1,1,1]) : (seed b L).Separable := by
  classical
  have hh : (seed b L).eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero,seed_base hm]
    exact pow_ne_zero 4 hb
  have hn : seed b L ≠ 0 := fun h => hh (by rw [h,eval_zero])
  apply (nodup_roots_iff_of_splits hn (IsAlgClosed.splits _)).mp
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  rw [count_roots]
  by_cases hz : z = 0
  · rw [hz,rootMultiplicity_eq_zero hh]; decide
  rw [seed,rootMultiplicity_mul hn,rootMultiplicity_eq_zero (by simp [IsRoot,hb]),zero_add,
    ← inv_inv z,order_reverse _ (inv_ne_zero hz)]
  by_contra! he
  have ht := (masses_mem L).mpr ⟨_,(GD.root_mem hm.ne_zero).mpr
    (show 0 < L.rootMultiplicity z⁻¹ by omega),rfl⟩
  simp [hl] at ht
  omega

structure Simple (P Q W A : Plane K) (f : K[X]) (b J : K) : Prop
    extends Ten P Q W J, Sparse P Q W where
  bn : b ≠ 0
  jn : J ≠ 0
  base : f.coeff 0 = b^4
  deg : f.natDegree = 3
  root : border A = f
  square : Agree 3 P (A^2)
  cube : Agree 3 Q (A^3)
  small : Width P 8
  large : Width Q 12
  middle : Width A 3
  low : ∀ i, 0 < i → i < 3 → tab A 0 i = 0
  fourth : tab P 4 4 = 0
  sixth : tab W 6 6 = 0
  eighth : tab Q 8 8 = 0
  top : Bound (axis 0) P 6
  moments : ∀ n, 0 < n → n ≤ 4 → ∃ S, FoldPlane.Moment (tab P) S b n
  contact : FoldPlane.Contact P W f

theorem step_low (h : Agree 7 U (P+step z*B)) : Agree 3 U P := by
  refine (h.weaken (by decide)).trans ?_
  rw [Agree,add_sub_cancel_left]
  exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by decide : 3 ≤ 4)).trans (step_dvd z)) _

theorem Raw.simple [CharZero K] (h : Raw P Q W f b J) (hs : f.Separable) :
    ∃ U V E A, Simple U V E A f b J := by
  obtain ⟨A,B,N,ha,ht,hl⟩ := h.toSource.root ⟨hs,h.first,h.second⟩
  have h₀ : tab A 0 0 = b^4 := by rw [← tab_border,ha,h.base]
  have hh : (border A).eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero,tab_border,h₀]; exact pow_ne_zero 4 h.bn
  have hd : (border A).natDegree = 3 := ha ▸ h.deg
  obtain ⟨M,hm,he⟩ := hl.quotient h.jn hh (by rw [ha]; exact hs.ne_zero)
  obtain ⟨U,V,E,z,g⟩ := hl.model.shift h.toSource hh hm
  obtain ⟨hp,hq⟩ := hl.model.low_rows
  have hu := square_width hp ht hd h.p_degree
  obtain ⟨hw,hw'⟩ := g.width hl hu h.small h.large
  have hs' := g.sparse h.toSparse hm hu hd
  have hg := g.contact h.jn hl ht hm he
  rw [ha] at hg
  refine ⟨U,V,E,A,g.toTen,hs',h.bn,h.jn,h.base,h.deg,ha,
    (step_low g.first_low).trans hp,(step_low g.second_low).trans hq,hw,hw',hu,
    (first_column hp h.toSparse (h₀.trans_ne (pow_ne_zero 4 h.bn))).2.1,
    g.fourth,g.sixth,g.eighth,g.top,?_,hg⟩
  intro i hi hi'
  obtain ⟨S,hS⟩ := h.moments i hi (by omega)
  exact ⟨_,hS.low.move hp h.toSparse h₀ h.bn g.first_low hi'⟩

end J2.FiveRows
