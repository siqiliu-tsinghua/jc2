module

public import J2.ThreeEightyNine.EightSlope
public import J2.Poles.SingleOrbit
public import J2.Univariate.RootPower

/-! # The possible sizes of the first exterior split -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {z w u J : K} {f : K[X]} {p i k l n : ℕ} {W : Weight}

/-- At the first exterior split, the normalized nonzero mass is a multiple of
the step. The number `n` records the total multiplicity after dividing by six
and contracting the rotational orbits. -/
structure Split (P : Plane K) (p n : ℕ) : Prop where
  pos : 0 < p
  limit : p ≤ 9
  count : 0 < n
  room : p*n ≤ 11
  level : Level (dir p 1) P 66
  order : (faceCol (dir p 1) 66 P).rootMultiplicity 0 + 6*(p*n) = 66
  cases : n = 1 ∨ (p = 2 ∧ n ≤ 5) ∨ ((p = 4 ∨ p = 5) ∧ n = 2)

namespace Board

theorem size (h : Board P Q R f J) (hp : 0 < p) (hl : p ≤ 9) (hs : Level (dir p 1) P 66) :
    ∃ n : ℕ, (faceCol (dir p 1) 66 P).rootMultiplicity 0 + 6*(p*n) = 66 := by
  let g := faceCol (dir p 1) 66 P
  have ho := h.orders.2
  have hx : 0 < dir p 1 0 := by simpa
  have ht : Top (dir p 1) P 66 := top_of_mem (by simpa [Level] using hs) ho.vertex (by simp [wt_idx])
  have hd : g.natDegree = 66 := by simpa [g] using hs.faceCol_degree ho.vertex hx (by simp)
  obtain ⟨T,hT⟩ := face_orbits hp ht
  change Orbits g T p (g.rootMultiplicity 0) at hT
  have hm (a : K) : 6 ∣ T.rootMultiplicity a := by
    by_cases ha : a = 0
    · rw [ha,rootMultiplicity_eq_zero (show ¬ T.IsRoot 0 from hT.nz)]
      exact dvd_zero _
    obtain ⟨z,_,hz⟩ := hT.realize a ha
    rw [← hz]
    exact ho.orders (by simp) hx.ne' (by rw [dir_zero]; omega) ht z
  obtain ⟨c,U,hc,he⟩ := pow_of_orders hT.ne hm
  have hu : U ≠ 0 := by intro hv; apply hT.ne; simp [he,hv]
  rw [hT.total,he,natDegree_mul (C_ne_zero.mpr hc) (pow_ne_zero _ hu),
    natDegree_C,natDegree_pow,zero_add,mul_left_comm p 6] at hd
  exact ⟨U.natDegree,hd⟩

theorem beyond (h : Board P Q R f J)
    (hy : 0 < W 1) (hx : W 1 < W 0) (hl : W 0 < 10*W 1) (hp : Level W P 66)
    (hn : ¬ MonoRow W P 66) : ∃ p n, Split P p n := by
  have o := h.orders.2
  have hn' : ¬ ∃ x : K, PureRow W P 66 x := by
    rintro ⟨x,c,hc,he⟩
    norm_num at he
    have hg := faceCol_gaps hy hx (66*W 1) P
    have hm : (faceCol W (66*W 1) P).rootMultiplicity x = 66 := by
      rw [he,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc)
        (pow_ne_zero _ (X_sub_C_ne_zero _))),rootMultiplicity_C,zero_add,
        rootMultiplicity_X_sub_C_pow]
    by_cases h₀ : x = 0
    · exact hn (zero_mono hp o.vertex (by omega) hy (h₀ ▸ hm))
    have := hg.order_bound h₀
    have hd := hp.faceCol_degree o.vertex (by omega) hy
    norm_num at hd this
    omega
  obtain ⟨p,k,x,ht,hu,he,hk,_,hx',hz⟩ := proper h (by omega) hy hl hp hn'
  have hp₂ : 2 ≤ p := by
    by_contra! h'
    rw [show p = 1 by omega] at he
    simp at he
    omega
  have hw (d : Exponent) : wt W d = W 1*wt (dir p 1) d := by
    rw [wt_pair W,wt_dir,he]
    ring
  have hh : (66:ℤ)*W 1 = W 1*66 := mul_comm _ _
  have hlev : Level (dir p 1) P 66 := by
    simpa [Level] using (show Bound W P (66*W 1) from hp).rescale hy hw hh
  rw [faceCol,rescale_face hy.ne' hw hh] at hk
  change (faceCol (dir p 1) 66 P).rootMultiplicity x = 6*k at hk
  obtain ⟨n,hs⟩ := h.size ht hu hlev
  have hn' : n ≠ 0 := by
    intro h₀
    subst n
    simp at hs
    apply hn
    apply zero_mono hp o.vertex (by omega) hy
    change (faceCol W (66*W 1) P).rootMultiplicity 0 = 66
    rw [faceCol,rescale_face hy.ne' hw hh]
    exact hs
  have hb : p*n ≤ 11 := by omega
  refine ⟨p,n,ht,hu,by omega,hb,hlev,hs,?_⟩
  by_cases h₃ : p = 3
  · subst p
    have hk₀ := hz (by decide) (by decide) (by decide) (by decide)
    have hx₀ : x = 0 := by by_contra h₀; have := hx' h₀; omega
    subst x
    rw [hk] at hs
    omega
  interval_cases p <;> norm_num at hb ⊢ <;> omega

theorem after_mono (h : Board P Q R f J)
    (hp : Level (dir 1 1) P 66) (hm : MonoRow (dir 1 1) P 66) :
    Level (dir 10 1) P 66 ∨ ∃ p n, Split P p n := by
  by_cases h₉ : Level (dir 10 1) P 66
  · exact .inl h₉
  have hh := (hm.top (dir 10 1)).bound
  rw [wt_idx,Nat.cast_zero,zero_mul,zero_add] at hh
  obtain ⟨a,b,ha,hb,hl,d,hd,hlt⟩ := hp.next hh h₉
  let W := blend (dir 1 1) (dir 10 1) a b
  have hx : W 0 = a+b*10 := by simp [W,blend]
  have hy : W 1 = a+b := by simp [W,blend]
  rw [show a*(↑(66:ℕ)*dir 1 1 1)+b*(↑(66:ℕ)*dir 10 1 1) = ↑(66:ℕ)*W 1 by
    rw [hy]; simp; ring] at hl hd
  right
  apply beyond h (W := W) (by omega) (by omega) (by omega) hl
  intro hf
  rw [hf.eq hd,wt_idx,Nat.cast_zero,zero_mul,zero_add] at hlt
  exact lt_irrefl _ hlt

theorem normalize (h : Board P Q R f J) :
    ∃ U V T, Board U V T f J ∧ (Level (dir 10 1) U 66 ∨ ∃ p n, Split U p n) := by
  obtain ⟨P,Q,R,h,hp⟩ := h.lower (l := 4) (by decide) (by decide) h.table.first
  by_cases hn : ∃ x : K, PureRow (dir 1 1) P 66 x
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨hb,hf⟩ := hx.translate hp (by decide) (n := 1) (by decide)
    have hs : Board _ _ _ f J := ⟨h.shear (l := 1) (by decide) (by decide) x,h.heavy⟩
    exact ⟨_,_,_,hs,hs.after_mono hb hf⟩
  obtain ⟨p,k,x,_,_,he,hk,h₁,_⟩ := h.proper (by decide) (by decide) (by decide) hp hn
  norm_num at he hk
  have hp' : p = 1 := by omega
  have hk' := h₁ hp'
  have hs : Board _ _ _ f J := ⟨h.shear (l := 1) (by decide) (by decide) x,h.heavy⟩
  refine ⟨_,_,_,hs,.inr ⟨1,1,by decide,by decide,by decide,by decide,?_,?_,.inl rfl⟩⟩
  · exact hp.subst (bound_x K _) (bound_shiftY (n := 1) (by decide) x)
  have ht : (faceCol (dir 1 1) 66 P).rootMultiplicity x ≠ 0 := by omega
  have ho := OuterOrders.diagonal_shift hp (z := 0) x (by simpa using ht)
  norm_num at ho ⊢
  omega

end Board

end J2.ThreeEightyNine.Eights
