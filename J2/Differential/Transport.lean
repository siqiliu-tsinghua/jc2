module

public import J2.Differential.Primitive
public import J2.Approx.Window
public import J2.Light.Pair
public import J2.Poles.Forced
public import J2.Coefficients.Translation

/-! # Moving a truncated root and its first differential through a split -/

@[expose] public section
noncomputable section
namespace J2.Differential
open Polynomial Residue CommonRow Cluster

variable {K : Type*} [Field K] {P Q U V T W : Plane K} {z : K} {f g h : K[X]}
    {a b m n j r s q c k l i : ℕ} {E F : ℤ}

theorem focus_row (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hs : First P n h) (hc : a.Coprime b) (hb : 0 < b) :
    ∃ (u : ℕ) (L : K[X]), First (focus a b m P) u L ∧
      b*n+a*L.natDegree ≤ u+a*m ∧ u+a*m ≤ b*n+a*h.natTrailingDegree ∧ Gaps b L := by
  obtain ⟨W,rfl,rfl⟩ := hs.eq
  obtain ⟨u,T,ht,hn,hd,hd'⟩ := hp.next_row hb hs.ne
  refine ⟨u,border T,⟨hn,T,ht,rfl⟩,hd,hd',?_⟩
  have hit (j : ℕ) (hj : (border T).coeff j ≠ 0) : ∃ v, b*v+a*j = u+a*m := by
    have h' := (entry_row T u _).trans_ne hj
    rw [← ht] at h'
    obtain ⟨t,hh,he⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr h')
    have hw := hp t hh
    rw [idx_eq_iff,wt_inward,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul] at he
    rw [wt_inward,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul] at hw
    refine ⟨t 0,?_⟩
    rw [he.2]
    omega
  intro j k hj hk hlt
  obtain ⟨v,hv⟩ := hit j hj
  obtain ⟨w,hw⟩ := hit k hk
  have hdv : b ∣ a*(k-j) := by
    refine ⟨v-w,?_⟩
    rw [Nat.mul_sub,Nat.mul_sub]
    omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (hc.symm.dvd_of_dvd_mul_left hdv)
  omega

theorem arc (path : Shifts r s c k (center z P) Q U V) :
    ∃ p : K[X], p.eval 0 = z ∧ U = translateY p P := by
  generalize hu : center z P = R at path
  induction path with
  | refl => exact ⟨C z,by simp,by rw [← hu]; simp [translateY,center]⟩
  | @push _ _ _ i w _ t _ _ _ ih =>
    obtain ⟨p,hp,rfl⟩ := ih
    refine ⟨C w*X^i+p,by simp [t.ap.ne',hp],?_⟩
    simp [translateY,subst_subst,subst_along,shiftY,add_assoc]

theorem at_arc {p : K[X]} (hp : p.eval 0 = z) (hs : First (localJac E F P T) n h) :
    First (localJac E F (translateY p P) (translateY p T)) n (h.comp (X+C z)) := by
  obtain ⟨W,hw,rfl⟩ := hs.eq
  refine ⟨mt comp_X_add_C_eq_zero_iff.mp hs.ne,translateY p W,?_,?_⟩
  · rw [translateY,localJac_subst_y,hw]
    simp [along_dy,y]
  rw [translateY,border_subst,map_add,border_y,border_along,hp]

theorem at_arc_power (hd : x K^q ∣ P-T^r) (p : K[X]) :
    x K^q ∣ translateY p P-(translateY p T)^r := by
  rw [← map_pow,← map_sub]
  simpa only [translateY,map_pow,subst_x] using map_dvd (translateY p) hd

theorem focus_power [CharZero K] [IsAlgClosed K]
    (hp : Bound (inward a b) P (-((a:ℤ)*↑(r*m:ℕ))))
    (ht : Bound (inward a b) T (-((a:ℤ)*m))) (hc : a.Coprime b) (hb : 0 < b)
    (hd : x K^q ∣ P-T^r) (hq : a*m < b*q)
    (hr : 1 < r) (hm : 0 < m) (hg : g.natDegree = m)
    (hf : border (focus a b (r*m) P) = g^r)
    (test : ∀ {u : ℕ} {L : K[X]}, PowerRow r (focus a b (r*m) P) u L →
      b*q+a*L.natDegree ≤ u+a*(r*m) → Gaps b L → l ≤ u) :
    x K^l ∣ focus a b (r*m) P - (focus a b m T)^r := by
  rw [← ht.focus_power,focus,focus,← map_sub]
  by_cases hz : P-T^r = 0
  · rw [hz,map_zero]; exact dvd_zero _
  obtain ⟨n,h,hs⟩ := First.exists_of_ne hz
  have hn : q ≤ n := by
    by_contra! h'
    exact hs.ne (Polynomial.ext fun j => by rw [← hs.entry,x_dvd_entry hd h',coeff_zero])
  obtain ⟨u,L,hu,hd',_,gap⟩ := focus_row (hp.sub (ht.inward_power r)) hs hc hb
  have hw := (Nat.add_le_add_right (Nat.mul_le_mul_left b hn) _).trans hd'
  obtain ⟨W,hW,hL⟩ := hu.eq
  rw [focus,map_sub] at hW
  have hu' : 0 < u := by
    by_contra! hl
    have hx := congrArg border hW
    rw [show u = 0 by omega,pow_zero,one_mul,map_sub,hL] at hx
    change border (focus a b (r*m) P)-border (focus a b (r*m) (T^r)) = L at hx
    rw [hf,ht.focus_power,map_pow] at hx
    have hi : L.natDegree < (r-1)*m := by
      rw [show r*m = (r-1)*m+m by rw [← Nat.succ_mul,show (r-1).succ = r by omega],mul_add] at hw
      by_contra! hh
      have := Nat.mul_le_mul_left a hh
      omega
    rw [← hx] at hi
    exact hu.ne (hx.symm.trans (sub_eq_zero.mpr (GD.power_unique (by omega) hg hm hi)))
  have hr' : PowerRow r (focus a b (r*m) P) u L := by
    refine ⟨hu',hu.ne,focus a b m T,W,?_,hL⟩
    rw [← ht.focus_power]
    exact hW
  exact (pow_dvd_pow _ (test hr' hw gap)).trans ⟨W,by rw [map_sub,hW]⟩

variable [CharZero K]

theorem focus_bracket
    (hp : Bound (inward a b) P (-((a:ℤ)*↑(r*m:ℕ))))
    (ht : Bound (inward a b) T (-((a:ℤ)*m))) (hc : a.Coprime b) (hb : 0 < b)
    (hm : 0 < m) (hs : First (localJac E F P T) n h)
    {A B : ℤ} (hA : b*E-↑(a*(r*m):ℕ) = A) (hB : b*F-↑(a*m:ℕ) = B) :
    ∃ (u : ℕ) (L : K[X]),
      First (localJac A B (focus a b (r*m) P) (focus a b m T)) u L ∧
      b*n+a*L.natDegree ≤ u+a*(r*m+m-1) ∧ u+a*(r*m+m-1) ≤ b*n+a*h.natTrailingDegree ∧
      Gaps b L := by
  have hn : (b:K) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hs' : First (((b:ℤ):Plane K)*localJac E F P T) n (C (b:K)*h) := by
    obtain ⟨W,hw,rfl⟩ := hs.eq
    refine ⟨mul_ne_zero (C_ne_zero.mpr hn) hs.ne, MvPolynomial.C (b:K)*W,?_,?_⟩
    · rw [hw,mul_left_comm,map_natCast,Int.cast_natCast]
    rw [map_mul,border_C]
  have he : -((a:ℤ)*↑(r*m:ℕ)) + -(a*m:ℤ) + a = -(a*↑(r*m+m-1:ℕ):ℤ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hw := ((hp.localJac ht E F).C_mul (b:K))
  rw [map_natCast,show (b:Plane K) = ((b:ℤ):Plane K) by simp,inward_one,sub_neg_eq_add,he] at hw
  obtain ⟨u,L,h₁,h₂,h₃,h₄⟩ := focus_row hw hs' hc hb
  rw [natTrailingDegree_mul (C_ne_zero.mpr hn) hs.ne,xt_zero (by simpa using hn),zero_add] at h₃
  refine ⟨u,L,?_,h₂,h₃,h₄⟩
  rw [← hA,← hB,Nat.cast_mul,Nat.cast_mul a m,sub_eq_add_neg,sub_eq_add_neg,focus,focus,
    reindex_inward hp ht,he]
  exact h₁

variable [IsAlgClosed K]

theorem arc_order {p : K[X]} (he : p.eval 0 = z)
    (hp : Starts (translateY p P) (r*m)) (hm : 0 < m) (hr : 1 < r)
    (hb : Bound (inward a b) (translateY p P) (-((a:ℤ)*↑(r*m:ℕ))))
    (hd : x K^q ∣ P-T^r) (hq : 0 < q) (h₀ : a*m ≤ b*q)
    (hs : First (localJac E F P T) n h) :
    a*(r*m+m-1) ≤ b*n+a*h.rootMultiplicity z := by
  have ht := at_arc_power hd p
  have hu := (starts_pow hp ht.choose_spec hq hr.le).power_bound hp hm hr hb ht h₀ hq
  have hv := hb.localJac hu E F
  have hg := at_arc he hs
  obtain ⟨W,hw,hW⟩ := hg.eq
  rw [hw,inward_one,show -((a:ℤ)*↑(r*m:ℕ)) + -(a*m:ℤ) - -a = -(a*↑(r*m+m-1:ℕ):ℤ)
    by rw [Nat.cast_sub (by omega)]; push_cast; ring] at hv
  rw [rootMultiplicity_eq_natTrailingDegree,← hW]
  exact hv.order_row (hW.trans_ne hg.ne)

end J2.Differential
