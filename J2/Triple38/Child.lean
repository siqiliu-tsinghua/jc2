module

public import J2.Triple38.Cubic
public import J2.RatioMoment.Ramified
public import J2.RatioMoment.Heavy
public import J2.RatioMoment.Separate
public import J2.Poles.NestedSplit

/-! # The fourth row at the three simple children -/

@[expose] public section
noncomputable section
namespace J2.Triple38
open Polynomial Residue Poles
open scoped Classical

open MomentOrder RatioMoment Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H R : Plane K} {f : K[X]} {z J v : K} {i j w d : ℕ}

structure Child (P Q : Plane K) (f : K[X]) (J z : K) : Prop extends
    Face 3 8 3 13 3 P Q f J where
  root : f.rootMultiplicity z = 1
  small : ∀ t, f.rootMultiplicity t ≤ 1

namespace Child

variable (h : Child P Q f J z)
include h

omit [CharZero K] [IsAlgClosed K] in
private theorem power : border (P^5) = f^15 := by rw [map_pow,h.first,← pow_mul]

omit [CharZero K] [IsAlgClosed K] in
private theorem monic_power : (border (P^5)).Monic := by rw [h.power]; exact h.monic.pow _

omit [CharZero K] [IsAlgClosed K] in
private theorem size : (border (P^5)).natDegree = 45 := by rw [h.power,natDegree_pow,h.degree]

private theorem quiet (hi : i ≤ 4)
    (tests : i = 4 → ∀ d < 3, AtIndex (P^5) (y K^d*Q^2) 45 128 4 0) :
    Quiet (P^5) (Q^2) 128 i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have prev (j : ℕ) (hj : j < i) : Quiet (P^5) (Q^2) 128 j :=
      ih j hj (by omega) (by intros; omega)
    have hc : (group f 1).card ≤ 3 := by
      have := group_bound f 1
      rw [h.degree] at this
      omega
    let w := if i = 4 then 1 else 0
    refine separate_group (by decide) (by omega) h.power h.monic h.size hc
      (w := w) ?_ ?_
    · intro t ht q v hq hv
      have hu := h.small t
      have he : f.rootMultiplicity t = 1 := by omega
      rw [he,map_pow,map_pow] at hv
      have ho : (border (P^5)).rootMultiplicity t = 15 := by
        rw [h.power,order_pow h.monic.ne_zero,he,mul_one]
      have hh := before prev (by decide) h.monic_power h.size (by decide) (by decide) ho
      rw [map_pow,map_pow] at hh
      obtain ⟨_,_,path,_,t'⟩ := (h.chart he (by decide)).forced
        (by decide +kernel) (by decide : Nat.Coprime 2 1) rfl
      exact delayed t' (p := 5) (q := 2) (N := 128) (i := i)
        (by decide) (hq he) (by unfold w; split <;> omega) (by unfold w; split <;> decide)
        (hh.through (by decide) path hv rfl)
    by_cases he : i = 4
    · simpa [w,he] using tests he
    simp [w,he]

theorem impossible (s : Ramified 8 3 45 48 U V (P^5) (Q^2))
    (read : ∀ i ≤ 12, ∀ w, Value U (y K^w*V) 45 384 i 0) : False := by
  have ht (w : ℕ) (hw : w < 3) : AtIndex (P^5) (y K^w*Q^2) 45 128 4 0 := by
    interval_cases w
    · exact s.earlier (i := 13) (fun k hk => read k (by omega) _) (by decide)
        (by decide) (by decide)
    · exact s.skipped (read 0 (by decide) _) (by decide) (by decide)
    · exact s.skipped (read 0 (by decide) _) (by decide) (by decide)
  have hq := h.quiet (by decide : 4 ≤ 4) (fun _ => ht)
  have ho : (border (P^5)).rootMultiplicity z = 15 := by
    rw [h.power,order_pow h.monic.ne_zero,h.root,mul_one]
  have hv := hq.at_order h.monic_power ho (by decide) 0
  rw [map_pow,map_pow,pow_zero,one_mul] at hv
  obtain ⟨_,_,path,g,t⟩ := (h.chart h.root (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 2 1) rfl
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero z
  rw [h.root] at hG
  have hh := t.endForm g path h.first h.second (h.centered z) hG (d := 1) rfl (by decide) rfl
  have hl := (path.ratio hv (by decide)).leading (by decide) t.ap t.bp
    (t.first.inward_power 5) (t.second.inward_power 2) rfl (by decide)
  rw [t.first.initial_power,t.second.initial_power] at hl
  obtain ⟨W,hd,hr,ht⟩ := hl (by rw [natDegree_pow,hh.da])
  exact cubic hh (by norm_num [h.jn]) hd (by simpa using hr) ht

end Child

end J2.Triple38
