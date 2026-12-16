module

public import J2.CommonRow.Index
public import J2.MomentLimit.Proportion
public import J2.Differential.Transport

/-! # The common row on a light branch before its height reaches zero -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V T : Plane K} {f g h : K[X]} {z w J : K}
    {r s D B n i k c a b d j N : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem light_compare (hl : Law D (r*s*D) n f i g)
    (hi : i < n) (hz : f.rootMultiplicity z = k)
    (hs : First T i (g.comp (X+C z))) (hb : 0 < b)
    (hd : b*D = a*k+d)
    (ht : zoom a b T = x K^(a*(r*s*k))*U) (he : First U j h) :
    D*j ≤ i*d ∧ (d*h.natDegree+j*k = r*s*d*k → i*d = D*j) := by
  obtain ⟨h₁,h₂⟩ := hs.compare hb ht he
  have ho := hl.orders hi z
  rw [hz,rootMultiplicity_eq_natTrailingDegree] at ho
  have hu : D*j ≤ i*d := by linear_combination D*h₂ + a*ho + i*hd
  refine ⟨hu,fun eq => le_antisymm ?_ hu⟩
  apply Nat.le_of_mul_le_mul_left _ hb
  linear_combination d*h₁ - a*eq - j*hd

omit [IsAlgClosed K] in
theorem before_source {F : ℕ → Plane K → Plane K → Plane K}
    (ef : Expansion r s F) (hr : 0 < r) (hd : 0 < d) (hk : 0 < k)
    (hp : (border U).natDegree = r*k) (hq : border V ≠ 0)
    (hn : J ≠ 0)
    (hj : localJac (↑(r*d:ℕ)) (↑(s*d:ℕ)) U V = MvPolynomial.C J*x K^N)
    (he : First (F d U V) j h) (hlt : j < N) :
    d*h.natDegree+j*k = r*s*d*k ∧
    ∀ w : K, r*d ∣ j*(border U).rootMultiplicity w := by
  have hp' : 0 < (border U).natDegree := hp.symm ▸ Nat.mul_pos hr hk
  have hu := ne_zero_of_natDegree_gt hp'
  have hs := ef.leadingJac hr hd hq (P := U) (Q := V)
    (n := N) (g := C J) ⟨C_ne_zero.mpr hn,MvPolynomial.C J,hj.trans (mul_comm _ _),border_C _⟩
  have hrel := (layer_border rfl hu (↑r*↑d)).rel (he.layer (↑(r*s*d:ℕ)))
    (hs.layer _) (by omega)
  have hpos : 0 < (r:ℤ)*d := by positivity
  constructor
  · have heq := hrel.degrees hpos hu he.ne hp'
    rw [hp] at heq
    push_cast at heq
    apply Nat.eq_of_mul_eq_mul_left hr
    apply Int.ofNat_inj.mp
    push_cast
    linear_combination heq
  intro w
  have ho := hrel.orders hpos hu he.ne hp' w
  rw [← Int.natCast_dvd_natCast]
  push_cast at ho ⊢
  exact ⟨s*(border U).rootMultiplicity w-h.rootMultiplicity w,by linear_combination ho⟩


omit [IsAlgClosed K] [CharZero K] in
theorem arc_starts {p : K[X]} (hp : border P = f^r) (hf : f ≠ 0)
    (hz : f.rootMultiplicity z = k) (he : p.eval 0 = z) :
    Starts (translateY p P) (r*k) := by
  apply Double.Column.starts (f := f.comp (X+C z))
  · rw [translateY,border_subst,map_add,border_y,border_along,he,hp,pow_comp]
  · exact mt comp_X_add_C_eq_zero_iff.mp hf
  rw [rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,comp_X,← rootMultiplicity_eq_natTrailingDegree,hz]

omit [IsAlgClosed K] in
theorem Index.light_order {p : K[X]}
    (hi : Index r s D ((r+s)*D-c) P Q f i) (hlt : i < (r+s)*D-c)
    (h : Face r s D c B P Q f J) (hz : f.rootMultiplicity z = k) (hk : 0 < k)
    (he : p.eval 0 = z) (ha : 0 < a) (hb : 0 < b)
    (hd : b*D = a*k+d) (hd' : 0 < d) (hc : b*c < a)
    (hp : Bound (inward a b) (translateY p P) (-((a:ℤ)*↑(r*k:ℕ))))
    (hq : Bound (inward a b) (translateY p Q) (-((a:ℤ)*↑(s*k:ℕ)))) (w : K) :
    r*D ∣ i*(col (front (translateY p P) (r*k) a b)).rootMultiplicity w := by
  let U := focus a b (r*k) (translateY p P)
  let V := focus a b (s*k) (translateY p Q)
  let N := (r+s)*d+(a-b*c)
  have hr := Nat.zero_lt_of_lt h.left
  have hj : localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) (translateY p P) (translateY p Q) =
      MvPolynomial.C J*x K^((r+s)*D-c) := by
    rw [translateY,localJac_subst_y,h.equation]
    simp [along_dy,y]
  have hsrc : localJac (↑(r*d:ℕ)) (↑(s*d:ℕ)) U V =
      MvPolynomial.C ((b:K)*J)*x K^N := by
    have hdZ := congrArg (Nat.cast : ℕ → ℤ) hd
    push_cast at hdZ
    have ht := inward_source hp hq hj
    rw [show (b:ℤ)*↑(r*D:ℕ)+-((a:ℤ)*↑(r*k:ℕ)) = ↑(r*d:ℕ) by
        push_cast; linear_combination (r:ℤ)*hdZ,
      show (b:ℤ)*↑(s*D:ℕ)+-((a:ℤ)*↑(s*k:ℕ)) = ↑(s*d:ℕ) by
        push_cast; linear_combination (s:ℤ)*hdZ, Int.cast_natCast] at ht
    convert ht using 3 <;> try rfl
    have heq : (N:ℤ) = -((a:ℤ)*↑(r*k:ℕ))+-((a:ℤ)*↑(s*k:ℕ))+a+b*↑((r+s)*D-c:ℕ) := by
      unfold N
      rw [Nat.cast_sub h.bound,Nat.cast_add,Nat.cast_sub hc.le]
      have hd'' := congrArg (Nat.cast : ℕ → ℤ) hd
      push_cast at hd'' ⊢
      linear_combination -(r+s:ℤ)*hd''
    exact (Int.toNat_natCast _).symm.trans (congrArg Int.toNat heq)
  have hdg {R : Plane K} {l : ℕ} (hR : border R = f^l)
      (hw : Bound (inward a b) (translateY p R) (-((a:ℤ)*↑(l*k:ℕ)))) :
      (border (focus a b (l*k) (translateY p R))).natDegree = l*k := by
    exact (arc_starts hR h.monic.ne_zero hz he).column_degree ha hb hw
  have hq' : border V ≠ 0 := ne_zero_of_natDegree_gt
    ((Nat.mul_pos (by have := h.right; omega : 0 < s) hk).trans_eq (hdg h.second hq).symm)
  have hJ := mul_ne_zero (Nat.cast_ne_zero.mpr hb.ne') h.jn
  obtain ⟨F,g,ef,et,hl⟩ := hi.witness
  have hs : First (F D (translateY p P) (translateY p Q)) i (g.comp (X+C z)) := by
    obtain ⟨W,hw,rfl⟩ := et.eq
    refine ⟨mt comp_X_add_C_eq_zero_iff.mp et.ne,translateY p W,?_,?_⟩
    · rw [translateY,ef.move,hw,map_mul,map_pow,subst_x]
    rw [translateY,border_subst,map_add,border_y,border_along,he]
  obtain ⟨j,H,hH⟩ := First.exists_of_ne (show F d U V ≠ 0 by
    intro hz'
    have hu := ef.leadingJac hr hd' hq' (P := U)
      (n := N) (g := C ((b:K)*J))
      ⟨C_ne_zero.mpr hJ,MvPolynomial.C _,hsrc.trans (mul_comm _ _),border_C _⟩
    exact hu.nonzero (by simp [hz',localJac,radial]))
  obtain ⟨hu,hu'⟩ := light_compare hl hlt hz hs hb hd (ef.focus hd hp hq) hH
  have hj' : j < N := by
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    exact hu.trans_lt ((Nat.mul_lt_mul_of_pos_right (hlt.trans_le (Nat.sub_le _ _)) hd').trans_le
      (by unfold N; rw [mul_right_comm (r+s),mul_comm _ D]; exact Nat.mul_le_mul_left D (Nat.le_add_right _ _)))
  obtain ⟨eq,ho⟩ := before_source ef hr hd' hk (hdg h.first hp) hq' hJ hsrc hH hj'
  rw [← show border U = col (front (translateY p P) (r*k) a b) from hp.border_reindex 1]
  apply (mul_dvd_mul_iff_left hd'.ne').mp
  rw [← mul_assoc d i,mul_comm d i,hu' eq,mul_assoc,show d*(r*D) = D*(r*d) by ring]
  exact mul_dvd_mul_left D (ho w)

end J2.CommonRow
