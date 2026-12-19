module

public import J2.Residue.RationalWeight
public import J2.GD.Unit

/-! # Residue estimates with a lower bound on the order of the bracket -/

@[expose] public section
noncomputable section
namespace J2.Residue

variable {K : Type*} [Field K] {P Q B R : Plane K} {k m N i E F : ℕ} {c : ℤ}

/-- The numerator can have an arbitrary polynomial factor. Only the order of
the original bracket is needed after rescaling the two powers. -/
def DivFraction (P Q : Plane K) (E F : ℕ) (c : ℤ) : Prop :=
  ∃ (U V : Plane K) (p D G : ℕ), 0 < p ∧ P = U^p ∧ E = p*D ∧ F = p*G ∧
    V^p ∣ Q ∧ x K^((D:ℤ)+G-c).toNat ∣ localJac D G U V

namespace DivFraction
variable {a b : ℕ}

theorem centered (h : DivFraction P Q E F c) (z : K) :
    DivFraction (center z P) (center z Q) E F c := by
  obtain ⟨U,V,p,D,G,hp,rfl,rfl,rfl,hd,hs⟩ := h
  rw [map_pow]
  refine ⟨_,center z V,p,D,G,hp,rfl,rfl,rfl,?_,GD.center_dvd hs z⟩
  simpa only [map_pow] using map_dvd (center z) hd

theorem regular [CharZero K] (h : DivFraction P Q 0 F c) (hc : c ≤ 0)
    (hp : 0 < (border P).natDegree) : x K^F ∣ Q := by
  obtain ⟨U,V,p,D,G,hp',rfl,he,rfl,hd,hs⟩ := h
  obtain rfl := (Nat.mul_eq_zero.mp he.symm).resolve_left hp'.ne'
  rw [map_pow,Polynomial.natDegree_pow] at hp
  have hu : 0 < (border U).natDegree := Nat.pos_of_ne_zero (by
    intro he; rw [he,mul_zero] at hp; omega)
  rw [mul_comm,pow_mul]
  rw [Nat.cast_zero] at hs
  have h' : x K^G ∣ localJac 0 G U V := dvd_trans (pow_dvd_pow _ (by omega)) hs
  exact (pow_dvd_pow_of_dvd (numerator hu h') _).trans hd

theorem change_bracket (hj : x K^((E:ℤ)+F-c).toNat ∣ localJac E F P Q)
    (hc : c ≤ E) (hle : a*k ≤ b*E) (hw : Bound (inward a b) P (-((a:ℤ)*k))) :
    x K^((↑(b*E-a*k:ℕ):ℤ)+↑(b*F:ℕ)-(b*c-a)).toNat ∣
      localJac ↑(b*E-a*k:ℕ) ↑(b*F:ℕ) (reindex (inward a b) (-((a:ℤ)*k)) 1 P) (zoom a b Q) := by
  have he : ((↑(b*E-a*k:ℕ):ℤ)+↑(b*F:ℕ)-(b*c-a)).toNat =
      a+b*((E:ℤ)+F-c).toNat-a*k := by
    rw [Nat.cast_sub hle]
    simp only [Nat.cast_mul]
    have ht : (↑b:ℤ)*E-a*k+↑b*F-(b*c-a) = ↑(a+b*((E:ℤ)+F-c).toNat:ℕ)-↑(a*k:ℕ) := by
      rw [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg (by omega : 0 ≤ (E:ℤ)+F-c),Nat.cast_mul]
      ring
    rw [ht]
    omega
  rw [he]
  by_cases hl : a*k ≤ a+b*((E:ℤ)+F-c).toNat
  · obtain ⟨W,hW⟩ := hj
    rw [GD.unit_zoom hw hle hl hW]
    exact dvd_mul_right _ _
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge hl),pow_zero]
  exact one_dvd _

theorem change (h : DivFraction P Q E F c) (hs : Starts P k) (hk : 0 < k)
    (hc : c*k ≤ E) (hle : a*k ≤ b*E)
    (hw : Bound (inward a b) P (-((a:ℤ)*k))) :
    DivFraction (reindex (inward a b) (-((a:ℤ)*k)) 1 P)
      (zoom a b Q) (b*E-a*k) (b*F) (b*c-a) := by
  obtain ⟨U,V,p,D,G,hp,rfl,rfl,rfl,hd,hj⟩ := h
  have hn : border U ≠ 0 := by
    intro he
    exact hs.ne (by rw [map_pow,he,zero_pow hp.ne'])
  let l := (border U).natTrailingDegree
  have he : p*l = k := (trailing_pow _ hn _).symm.trans ((map_pow border U p) ▸ hs.ord)
  subst k
  have hl : 0 < l := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hk; omega)
  have h₀ : c ≤ D := by
    rw [Nat.cast_mul,Nat.cast_mul,mul_left_comm] at hc
    simpa using less_count (le_of_mul_le_mul_left hc (Int.natCast_pos.mpr hp)) hl
  rw [mul_left_comm a,mul_left_comm b] at hle
  have h₁ := Nat.le_of_mul_le_mul_left hle hp
  rw [show -((a:ℤ)*↑(p*l:ℕ)) = (p:ℤ)*(-(a*l)) by push_cast; ring] at hw ⊢
  have hu := RationalSource.unpower hp hw
  rw [hu.reindex_pow,mul_left_comm b,mul_left_comm a,← Nat.mul_sub]
  rw [mul_left_comm b p G]
  refine ⟨_,zoom a b V,p,b*D-a*l,b*G,hp,rfl,rfl,rfl,?_,change_bracket hj h₀ h₁ hu⟩
  simpa only [map_pow] using map_dvd (zoom a b) hd


end DivFraction

theorem Piece.div_end [CharZero K] (h : Piece P Q B R k N) (hk : 0 < k)
    (hi : i < N) (hr : entry R i (k-1) ≠ 0) (hj : DivFraction P Q E F c)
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
theorem Piece.div_weight [CharZero K] [IsAlgClosed K] (h : Piece P Q B R k N)
    (hk : 0 < k) (he : border B = Polynomial.X^k) (hi : i+2*E < N)
    (hr : entry R i (k-1) ≠ 0) (hj : DivFraction P Q E F c) (hc : c*k ≤ E) :
    (E:ℤ) ≤ ((E:ℤ)+i-F)*k := by
  by_contra! hh
  induction k using Nat.strong_induction_on generalizing P Q B R N i E F c with
  | h k ik =>
    induction E using Nat.strong_induction_on generalizing P Q B R N i F c with
    | h E id =>
      have hE := Nat.pos_of_ne_zero (h.div_end hk (by omega : i < N) hr hj hc hh)
      have hs := h.starts hk he (by omega)
      obtain ⟨a,b,ha,hb,hle,hw,ht⟩ := slope hs hk hE
      have hN := shift_precision hi hb hle
      have hi' : b*i+a*(k-1) < b*N-a*k := by omega
      have h₁ := Nat.mul_lt_mul_of_pos_left (by omega : E < N) hb
      have h' := h.zoom hk he ha hb hw (show a*k+(b*N-a*k) ≤ b*N by omega)
      have hr' : entry (Residue.zoom a b R) (b*i+a*(k-1)) (k-1) ≠ 0 := by rw [entry_zoom a hb]; exact hr
      have hj' := hj.change hs hk hc hle hw
      have hc' := shift_excess hc hle
      have hh' := shift_weight hh hk hb hle
      have hneq := h'.div_end hk hi' hr' hj' hc' hh'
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

end J2.Residue
