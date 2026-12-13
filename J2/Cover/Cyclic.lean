module

public import J2.Residue.Dilate
public import J2.Poles.Gather

/-! # Descent of a coefficient from a cyclic cover

If the residue at a fixed index has trivial character, every contribution
in a nonzero orbit is identical. The result applies to arbitrary powers.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Cover
open Residue

variable {K : Type*} [Field K] {P Q U R : Plane K}
  {u v E F i k m n r N a b : ℕ} {x y z w t L : K} {f : Polynomial K}

def Character (u v E : ℕ) (P : Plane K) :=
  ∀ t : K, t^v = 1 → dilate t (t^u) (t^E)⁻¹ P = P

theorem unity (ht : t^v = 1) (h : a ≡ b [MOD v]) : t^a = t^b := by
  have aux (n : ℕ) : t^(n%v) = t^n := by
    conv_rhs => rw [← Nat.mod_add_div n v,pow_add,pow_mul,ht,one_pow,mul_one]
  exact (aux a).symm.trans ((congrArg (fun i => t^i) (show a%v = b%v from h)).trans (aux b))

theorem from_mixed (hv : 0 < v) (hp : Bound (mixed u v) P E) (a : K) :
    Character u v E (C a*reindex (mixed u v) E 1 P) := by
  intro t ht
  have hn : t ≠ 0 := fun he => one_ne_zero (ht.symm.trans (by rw [he,zero_pow hv.ne']))
  ext d
  rw [← idx_eta d]
  change entry _ _ _ = entry _ _ _
  rw [entry_dilate,entry_scale]
  by_cases h : entry (reindex (mixed u v) E 1 P) (d 0) (d 1) = 0
  · rw [h,mul_zero,mul_zero]
  rw [entry,idx_eta] at h
  obtain ⟨l,hl,rfl⟩ := reindex_hit (mem_support_iff.mpr h)
  have hh := hp _ hl
  rw [wt_mixed,← Nat.cast_mul,← Nat.cast_mul] at hh
  rw [idx_left,idx_right,wt_mixed,← Nat.cast_mul,← Nat.cast_mul,← pow_mul,← pow_add,
    show ((E:ℤ)-(↑(u*l 1:ℕ)-↑(v*l 0:ℕ))).toNat+u*l 1 = E+v*l 0 by omega,
    pow_add,pow_mul,ht,one_pow,mul_one,inv_mul_cancel₀ (pow_ne_zero E hn),one_mul]

theorem Character.pow (h : Character u v E P) (n : ℕ) :
    Character u v (E*n) (P^n) := by
  intro t ht
  have hh := h t ht
  rw [dilate,pow_mul,← inv_pow,map_pow,map_pow,← mul_pow,← dilate,hh]

theorem agree (hP : Character u v E P) (hQ : Character u v F Q)
    (hv : 0 < v) (ha : a*u ≡ 1 [MOD v]) (he : E+i ≡ F+u [MOD v])
    (hm : 0 < m) (hi : i < N) (hx : x ≠ 0) (hy : y^v = x^v)
    (h₁ : Value (center x P) (center x Q) m N i z)
    (h₂ : Value (center y P) (center y Q) m N i w) : z = w := by
  have hd : (y/x)^v = 1 := by rw [div_pow,hy,div_self (pow_ne_zero _ hx)]
  let t := (y/x)^a
  have ht : t^v = 1 := by rw [show t = _ from rfl,← pow_mul,mul_comm a,pow_mul,hd,one_pow]
  have hn : t ≠ 0 := fun he => one_ne_zero (ht.symm.trans (by rw [he,zero_pow hv.ne']))
  have hty : t^u*x = y := by
    unfold t
    rw [← pow_mul,unity hd ha,pow_one,div_mul_cancel₀ _ hx]
  have hi' : (t^F)⁻¹*t^i = (t^E)⁻¹*t^u := by
    have heq := unity ht he
    rw [pow_add,pow_add] at heq
    field_simp
    linear_combination heq
  rw [← hty] at h₂
  have hh := h₂.scale hm (pow_ne_zero _ hn) (inv_ne_zero (pow_ne_zero _ hn)) hi'
  rw [scale_center,scale_center,hP t ht,hQ t ht] at hh
  exact h₁.unique hh hi

theorem orbit_zero [CharZero K] [IsAlgClosed K]
    (h : Piece P Q U R (r*m) N) (hB : border U = f^r) (hf : f.Monic)
    (hd : f.natDegree = m) (h₀ : f.IsRoot 0) (hr : 0 < r)
    (hP : Character u v E P) (hQ : Character u v F Q)
    (hv : 0 < v) (ha : a*u ≡ 1 [MOD v]) (he : E+i ≡ F+u [MOD v])
    (hk : 0 < k) (hi : i < N) (hx : x ≠ 0) (hxx : f.rootMultiplicity x = k)
    (hx' : ∀ y, y^v = x^v → f.rootMultiplicity y = k)
    (other : ∀ y, 0 < f.rootMultiplicity y → y^v ≠ x^v →
      Silent P Q r (f.rootMultiplicity y) N i y) (hz : entry R i (r*m-1) = 0) :
    Vanishes (center x P) (center x Q) (r*k) N i := by
  classical
  let l := f.roots.toFinset.toList.filter (fun y => y^v = x^v)
  have mem (y : K) : y ∈ l ↔ y^v = x^v := by
    simp only [l,List.mem_filter,Finset.mem_toList,Multiset.mem_toFinset,decide_eq_true_eq,
      Polynomial.mem_roots hf.ne_zero]
    exact ⟨And.right,fun hy => ⟨(Polynomial.rootMultiplicity_pos hf.ne_zero).mp
      (by rw [hx' y hy]; exact hk),hy⟩⟩
  have hm : (0::l).Nodup := by
    rw [List.nodup_cons,mem,zero_pow hv.ne']
    exact ⟨(pow_ne_zero _ hx).symm,List.Nodup.filter _ (Finset.nodup_toList _)⟩
  have hmem := (mem x).mpr rfl
  obtain ⟨g,hg,hv'⟩ := h.gather hB hf hd h₀ hr hi hm
    (fun y hy => by rw [hx' _ ((mem y).mp hy)]; exact hk)
    (fun y hy hn => other y hy (mt (mem y).mpr hn))
  have hxv := hv' x hmem
  rw [hxx] at hxv
  have heq : l.map g = List.replicate l.length (g x) := by
    rw [← List.map_const']
    apply List.map_congr_left
    intro y hy
    have hh := hv' y hy
    have he' := (mem y).mp hy
    rw [hx' _ he'] at hh
    exact (agree hP hQ hv ha he (Nat.mul_pos hr hk) hi hx he' hxv hh).symm
  rw [hz,heq,List.sum_replicate,nsmul_eq_mul] at hg
  have hn : l.length ≠ 0 := by
    intro h
    simp [List.length_eq_zero_iff.mp h] at hmem
  rw [(mul_eq_zero.mp hg).resolve_left (Nat.cast_ne_zero.mpr hn)] at hxv
  exact hxv

end J2.Cover
