module

public import J2.Twelve400.Pair
public import J2.Twelve400.Axis
public import J2.Cover.Representatives

/-! # The three pairs of double points at relative slope three halves -/

@[expose] public section
noncomputable section
namespace J2.Twelve400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD

variable [CharZero K] [IsAlgClosed K]

open scoped Classical

theorem double_value (g : Face 3 4 4 5 12 P Q f J) (hz : f.rootMultiplicity z = 2)
    (hv : Value (center z P) (center z Q) 6 256 7 v) :
    v ≠ 0 ∧ ∀ j, Value (center z P) (center z (y K^j*Q)) 6 256 7 (z^j*v) := by
  obtain ⟨_,_,hs⟩ := pair (g.chart hz (by decide))
  refine ⟨fun hn => hs.nonzero (hn ▸ hv),fun j => ?_⟩
  have hb := RatioMoment.before (P := P) (Q := Q) (m := 36) (N := 256) (i := 0)
    (by simp) (by decide) (by rw [g.first];exact g.monic.pow 3)
    (by rw [g.first,natDegree_pow,g.degree]) (by decide) (by decide : 0 < 6)
    (z := z) (by rw [g.first,order_pow g.monic.ne_zero,hz])
  have ht : RatioMoment.Before (center z P) (center z Q) 6 256 7 := by
    refine ⟨hb.base,?_⟩
    intro i hi j
    obtain ⟨_,B,T,hT,hB,_⟩ := hb.base j
    refine ⟨_,_,hT,hB,?_⟩
    exact hs.delay (j := 0) (.inl hi) (by rw [pow_zero];exact one_dvd _) (by decide)
      ⟨_,_,hT,hB,rfl⟩
  have hw (j : ℕ) (hj : 0 < j) : Value (center z P) (y K^j*center z Q) 6 256 7 0 := by
    obtain ⟨_,B,T,hT,hB,_⟩ := hb.base j
    refine ⟨_,_,hT,hB,?_⟩
    apply hs.delay (G := y K^j) (j := 1) (.inr ⟨rfl,by decide⟩) _ (by decide) ⟨_,_,hT,hB,rfl⟩
    rw [map_pow,show zoom 1 2 (y K) = x K^1*y K from subst_y _ _,mul_pow,← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  rw [map_mul]
  have h := before_eval ht hv hw (center z (y K^j))
  rw [border_center,map_pow border,border_y,eval_comp,eval_add,eval_X,zero_add,eval_C,eval_pow,eval_X] at h
  exact h

theorem double_delay (g : Face 3 4 4 5 12 P Q f J)
    (ho : Orbits f l 2 0) (hl : Opposite.masses l = [2,2,2]) (hi : i < 7)
    (hv : AtIndex P (G*Q) 36 256 i v) : v = 0 := by
  obtain ⟨D,T,ht,rfl⟩ := hv
  by_contra hn
  obtain ⟨z,k,U,W,hk,_,he,hp,hw,hn⟩ := ht.pole (by decide) (by omega : i < 256) hn
  rw [g.first,order_pow g.monic.ne_zero] at he
  have hz' := (root_mem g.monic.ne_zero).mpr (show 0 < f.rootMultiplicity z by omega)
  have hz := (ho.common_order (n := 2) (by simp [hl]) hz').2
  rw [hz] at he
  subst k
  have h : Value (center z P) (center z (G*Q)) 6 256 i _ := ⟨_,_,hp,hw,rfl⟩
  rw [map_mul] at h
  obtain ⟨_,_,hs⟩ := pair (g.chart hz (by decide))
  exact hn (hs.delay (j := 0) (.inl hi) (by rw [pow_zero];exact one_dvd _) (by decide) h)

theorem Scene.double_delay (g : Scene P Q R H f l J 3 4 5 [2,2,2]) :
    Delay P Q 12 := by
  obtain ⟨a,b,J',ha,hb,h⟩ := normalized_child g.chart g.tie g.cut g.split
  intro i j v hi hj hk hv
  by_contra hn
  have hh := g.first hv hn (by omega)
  have hw := g.pass hv ha b (k := 2*i-3*(j+13)) (N := 256) (by omega) (by omega)
  exact mul_ne_zero (div_ne_zero hb ha) hn (Twelve400.double_delay h g.orbits g.masses (by omega) hw)

theorem orbit_sums (ho : Orbits f l m 0) (w : K → K)
    (hc : ∀ z ∈ f.roots.toFinset, ∀ y ∈ f.roots.toFinset, y^m = z^m → w z = w y)
    (hn : ∀ z ∈ f.roots.toFinset, w z ≠ 0)
    (hd : 0 < l.roots.toFinset.card)
    (h : ∀ i < l.roots.toFinset.card, (∑ z ∈ f.roots.toFinset, z^(m*i)*w z) = 0) : False := by
  obtain ⟨g,hg,hm,_⟩ := ho.representatives hc
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hd
  apply hn _ (hm z hz)
  apply Orbit360.moments_zero (h := id) (v := fun z => w (g z)) hz (Set.injOn_id _)
  intro i hi
  obtain ⟨q,hq,hq',he⟩ := ho.zero_sum (h i hi) (by
    intro z hz y hy hzy
    rw [pow_mul,pow_mul,hzy,hc z hz y hy hzy])
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro a ha
  rw [pow_mul,hq,hc (g a) (hm a ha) (q a) (hq' a ha) ((hq a).trans (hg a).symm)]
  rfl

theorem double_signal (g : Face 3 4 4 5 12 P Q f J)
    (ho : Orbits f l 2 0) (hl : Opposite.masses l = [2,2,2])
    (hp : Cover.Character 1 2 0 P) (hq : Cover.Character 1 2 0 Q)
    (hv : ∀ i ≤ 2, AtIndex P (y K^(2*i)*Q) 36 256 7 0) : False := by
  have hz (z : K) (hz : z ∈ f.roots.toFinset) : z ≠ 0 ∧ f.rootMultiplicity z = 2 :=
    ho.common_order (by simp [hl]) hz
  have hb : border P = C 1*f^3 := by rw [map_one,one_mul,g.first]
  have hm := hv 0 (by decide)
  rw [mul_zero,pow_zero,one_mul] at hm
  obtain ⟨w,_,hw⟩ := hm.root_sum hb one_ne_zero g.monic g.degree
    (by decide) (by decide) (by decide)
  have ht (z : K) (ha : z ∈ f.roots.toFinset) : Value (center z P) (center z Q) 6 256 7 (w z) := by
    have hh := hw z ((mem_roots g.monic.ne_zero).mp (Multiset.mem_toFinset.mp ha))
    rw [(hz z ha).2] at hh
    exact hh
  have hd : l.roots.toFinset.card = 3 := by
    simpa [Opposite.masses] using congrArg List.length hl
  apply orbit_sums ho w _ (fun z ha => (double_value g (hz z ha).2 (ht z ha)).1) (by omega)
  · intro i hi
    obtain ⟨u,hu,hu'⟩ := (hv i (by omega)).root_sum hb one_ne_zero g.monic g.degree
      (by decide) (by decide) (by decide)
    refine Eq.trans (Finset.sum_congr rfl ?_) hu
    intro z ha
    have hh := hu' z ((mem_roots g.monic.ne_zero).mp (Multiset.mem_toFinset.mp ha))
    rw [(hz z ha).2] at hh
    exact ((double_value g (hz z ha).2 (ht z ha)).2 _).unique hh (by decide)
  intro z ha y hy he
  exact Cover.agree hp hq (by decide) (a := 1) (by decide) (by decide) (by decide)
    (by decide) (hz z ha).1 he (ht z ha) (ht y hy)

theorem Scene.doubles (g : Scene P Q R H f l J 3 4 5 [2,2,2]) : False := by
  have h : Axis P Q R f J 12 := ⟨g.data,le_rfl,by decide,g.atOrigin,g.light⟩
  have t := g.tie
  obtain ⟨a,b,J',ha,_,hg⟩ := normalized_child g.chart t g.cut g.split
  apply double_signal hg g.orbits g.masses
    ((t.first.focus_character t.bp (by decide) (by decide)).scale a)
    ((t.second.focus_character t.bp (by decide) (by decide)).scale b)
  intro i hi
  have he := h.vanish g.double_delay (i := 23+3*i) (by omega) (j := 2*i) (by omega)
  have hu := g.pass he ha b (k := 7) (N := 256) (by omega) (by omega)
  rwa [mul_zero] at hu

end J2.Twelve400
