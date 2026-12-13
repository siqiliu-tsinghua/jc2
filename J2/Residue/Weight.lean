module

public import J2.Residue.Slope

/-!
# A degree bound for a residue on the regular side

With exterior degrees E,F and source index E+F-c, a nonzero coefficient
of order i above a pole of multiplicity k requires k*(E+i-F) ≥ E
provided ck ≤ E. No extensions to a field of Puiseux series are used.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Residue

variable {K : Type*} [Field K] {P Q B R : Plane K} {a b k m N i E F : ℕ} {c : ℤ}

def Source (P Q : Plane K) (E F : ℕ) (c : ℤ) : Prop :=
  ∃ J : K, localJac E F P Q = C J*x K^((E:ℤ)+F-c).toNat

theorem Source.centered (h : Source P Q E F c) (z : K) :
    Source (center z P) (center z Q) E F c := by
  obtain ⟨J,hj⟩ := h
  refine ⟨J,?_⟩
  rw [center,localJac_subst_y,hj]
  simp [y]

theorem Source.change (h : Source P Q E F c) (hc : c ≤ E) (hle : a*k ≤ b*E)
    (hp : Bound (inward a b) P (-((a:ℤ)*k))) :
    Source (reindex (inward a b) (-((a:ℤ)*k)) 1 P) (zoom a b Q) (b*E-a*k) (b*F) (b*c-a) := by
  obtain ⟨J,hj⟩ := h
  have he := inward_source hp (nonpos Q a b) hj
  rw [add_zero,add_zero,Int.toNat_of_nonneg (by omega : 0 ≤ (E:ℤ)+F-c)] at he
  refine ⟨((b:ℤ):K)*J,?_⟩
  rw [zoom_zero,Nat.cast_sub hle,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  rw [← sub_eq_add_neg] at he
  convert he using 5
  ring

theorem Source.zero (h : Source P Q 0 F c) (hc : c ≤ 0) :
    x K^F ∣ localJac 0 F P Q := by
  obtain ⟨J,hj⟩ := h
  rw [Nat.cast_zero] at hj
  rw [hj]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

theorem less_count {z : ℤ} (h : z*m ≤ E) (hle : k ≤ m) : z*k ≤ E := by
  rcases le_total z 0 with hz|hz
  · exact (mul_nonpos_of_nonpos_of_nonneg hz (Int.natCast_nonneg _)).trans (Int.natCast_nonneg _)
  · exact (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hle) hz).trans h

theorem shift_excess (h : c*k ≤ E) (hle : a*k ≤ b*E) : ((b:ℤ)*c-a)*k ≤ ↑(b*E-a*k:ℕ) := by
  rw [Nat.cast_sub hle,Nat.cast_mul,Nat.cast_mul,sub_mul,mul_assoc]
  exact sub_le_sub (mul_le_mul_of_nonneg_left h (Int.natCast_nonneg b)) le_rfl

theorem shift_weight (h : ((E:ℤ)+i-F)*k < E) (hk : 0 < k) (hb : 0 < b) (hle : a*k ≤ b*E) :
    ((↑(b*E-a*k:ℕ):ℤ)+↑(b*i+a*(k-1):ℕ)-↑(b*F:ℕ))*k < ↑(b*E-a*k:ℕ) := by
  rw [Nat.cast_sub hle,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_sub hk,Nat.cast_one,Nat.cast_mul]
  linear_combination (b:ℤ) * h

theorem shift_precision (h : i+2*E < N) (hb : 0 < b) (hle : a*k ≤ b*E) :
    b*i+a*(k-1)+2*(b*E-a*k) < b*N-a*k := by
  have ht := Nat.mul_lt_mul_of_pos_left h hb
  rw [Nat.mul_add,mul_left_comm b] at ht
  rw [Nat.mul_sub a, Nat.mul_sub 2]
  omega

theorem shrink_weight (hh : ((E:ℤ)+i-F)*m < E) (hk : 0 < k) (hle : k ≤ m) :
    ((E:ℤ)+i-F)*k < E := by
  rcases lt_or_ge ((E:ℤ)+i-F) 0 with hn|hn
  · exact (mul_neg_of_neg_of_pos hn (Int.natCast_pos.mpr hk)).trans_le (Int.natCast_nonneg E)
  · exact (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hle) hn).trans_lt hh

/-- The numerator may be any polynomial multiple of a power of a coordinate. Its exterior
degree includes the exponent. This handles higher moments. -/
def PowerSource (P Q : Plane K) (E F : ℕ) (c : ℤ) : Prop :=
  ∃ (U : Plane K) (G p : ℕ), U^p ∣ Q ∧ F = G*p ∧ Source P U E G c

theorem Source.power (h : Source P Q E F c) (p : ℕ) : PowerSource P (Q^p) E (F*p) c :=
  ⟨Q,F,p,dvd_refl _,rfl,h⟩

theorem Source.single (h : Source P Q E F c) : PowerSource P Q E F c :=
  ⟨Q,F,1,by rw [pow_one],(mul_one _).symm,h⟩

theorem Source.multiple (h : Source P Q E F c) (L : Plane K) :
    PowerSource P (L*Q) E F c := ⟨Q,F,1,by rw [pow_one]; exact dvd_mul_left _ _,(mul_one _).symm,h⟩

theorem PowerSource.centered (h : PowerSource P Q E F c) (z : K) :
    PowerSource (center z P) (center z Q) E F c := by
  obtain ⟨U,G,p,hd,rfl,hs⟩ := h
  refine ⟨_,_,p,?_,rfl,hs.centered z⟩
  simpa only [map_pow] using map_dvd (center z) hd

theorem PowerSource.change (h : PowerSource P Q E F c) (hc : c ≤ E) (hle : a*k ≤ b*E)
    (hp : Bound (inward a b) P (-((a:ℤ)*k))) :
    PowerSource (reindex (inward a b) (-((a:ℤ)*k)) 1 P) (zoom a b Q)
      (b*E-a*k) (b*F) (b*c-a) := by
  obtain ⟨U,G,p,hd,rfl,hs⟩ := h
  refine ⟨_,_,p,?_,(mul_assoc _ _ _).symm,hs.change hc hle hp⟩
  simpa only [map_pow] using map_dvd (zoom a b) hd

theorem PowerSource.regular [CharZero K] (h : PowerSource P Q 0 F c) (hc : c ≤ 0)
    (hp : 0 < (border P).natDegree) : x K^F ∣ Q := by
  obtain ⟨U,G,p,hd,rfl,hs⟩ := h
  rw [pow_mul]
  exact (pow_dvd_pow_of_dvd (numerator hp (hs.zero hc)) _).trans hd

theorem Piece.at_end [CharZero K] (h : Piece P Q B R k N) (hk : 0 < k)
    (hi : i < N) (hr : entry R i (k-1) ≠ 0) (hj : PowerSource P Q E F c)
    (hc : c*k ≤ E) (hh : ((E:ℤ)+i-F)*k < E) (he : E = 0) : False := by
  subst E
  have hc' := less_count hc hk
  rw [Nat.cast_one,mul_one,Nat.cast_zero] at hc'
  have hle : F ≤ i := by
    by_contra! hl
    exact hr (h.cancel hi (dvd_trans (pow_dvd_pow _ hl)
      (hj.regular hc' (h.degree hk (by omega)))))
  rw [Nat.cast_zero,zero_add] at hh
  exact not_le_of_gt hh (mul_nonneg (by omega) (Int.natCast_nonneg _))

set_option maxHeartbeats 600000 in
theorem Piece.power_weight [CharZero K] [IsAlgClosed K] (h : Piece P Q B R k N)
    (hk : 0 < k) (he : border B = Polynomial.X^k) (hi : i+2*E < N)
    (hr : entry R i (k-1) ≠ 0) (hj : PowerSource P Q E F c) (hc : c*k ≤ E) :
    (E:ℤ) ≤ ((E:ℤ)+i-F)*k := by
  by_contra! hh
  induction k using Nat.strong_induction_on generalizing P Q B R N i E F c with
  | h k ik =>
    induction E using Nat.strong_induction_on generalizing P Q B R N i F c with
    | h E id =>
      have hE := Nat.pos_of_ne_zero (h.at_end hk (by omega : i < N) hr hj hc hh)
      have hs := h.starts hk he (by omega)
      obtain ⟨a,b,ha,hb,hle,hw,ht⟩ := slope hs hk hE
      have hN := shift_precision hi hb hle
      have hi' : b*i+a*(k-1) < b*N-a*k := by omega
      have h₁ := Nat.mul_lt_mul_of_pos_left (by omega : E < N) hb
      have h' := h.zoom hk he ha hb hw (show a*k+(b*N-a*k) ≤ b*N by omega)
      have hr' : entry (Residue.zoom a b R) (b*i+a*(k-1)) (k-1) ≠ 0 := by rw [entry_zoom a hb]; exact hr
      have hj' := hj.change (by simpa using less_count hc hk) hle hw
      have hc' := shift_excess hc hle
      have hh' := shift_weight hh hk hb hle
      have hneq := h'.at_end hk hi' hr' hj' hc' hh'
      obtain ⟨z,l,U,W,hl,hk',hz,h'',he',hr''⟩ := h'.pole hk hi' hr'
      have hjs := hj'.centered z
      have hcs := less_count hc' hk'
      have hhs := shrink_weight hh' hl hk'
      rcases hk'.eq_or_lt with hkl|hlt
      · cases hkl
        obtain ⟨hcop,hwide⟩ := ht (lt_of_not_ge fun hge => hneq (Nat.sub_eq_zero_of_le hge))
        have heq := integer_of_full hs hk ha hb hcop hwide hw hz
        have he'lt : b*E-a*k < E := by rw [heq,one_mul]; have := Nat.mul_pos ha hk; omega
        exact id _ he'lt h'' he' hN hr'' hjs hcs hhs
      · exact ik _ hlt h'' hl he' hN hr'' hjs hcs hhs

theorem Piece.power_global [CharZero K] [IsAlgClosed K] (h : Piece P Q B R m N)
    (hm : 0 < m) (hi : i+2*E < N) (hr : entry R i (m-1) ≠ 0)
    (hj : PowerSource P Q E F c) (hc : c*m ≤ E) :
    (E:ℤ) ≤ ((E:ℤ)+i-F)*m := by
  obtain ⟨z,k,U,W,hk,hle,_,ht,he,hn⟩ := h.pole hm (by omega : i < N) hr
  by_contra! hh
  exact not_le_of_gt (shrink_weight hh hk hle)
    (ht.power_weight hk he hi hn (hj.centered z) (less_count hc hle))

theorem Piece.weight [CharZero K] [IsAlgClosed K] (h : Piece P Q B R k N)
    (hk : 0 < k) (he : border B = Polynomial.X^k) (hi : i+2*E < N)
    (hr : entry R i (k-1) ≠ 0) (hj : Source P Q E F c) (hc : c*k ≤ E) :
    (E:ℤ) ≤ ((E:ℤ)+i-F)*k :=
  h.power_weight hk he hi hr hj.single hc

theorem Piece.global_weight [CharZero K] [IsAlgClosed K] (h : Piece P Q B R m N)
    (hm : 0 < m) (hi : i+2*E < N) (hr : entry R i (m-1) ≠ 0)
    (hj : Source P Q E F c) (hc : c*m ≤ E) :
    (E:ℤ) ≤ ((E:ℤ)+i-F)*m :=
  h.power_global hm hi hr hj.single hc

end J2.Residue
