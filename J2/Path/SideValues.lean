module

public import J2.Path.SideExpansion
public import J2.Path.Charts
public import J2.Poles.MonicChart
public import J2.Residue.FirstWidth

/-! # Testing heavy points on a positive side before reading the selected component -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Residue

variable {K : Type*} [Field K] [CharZero K] {P Q H U V T W : Plane K}
    {a e : K} {r s g M B p q u v l D c i j N : ℕ}

/-- Vanishing required only at heavy nonzero centres. -/
def SideVanish (K : Type*) [Field K] (r s D c l j : ℕ) : Prop :=
  ∀ {U V : Plane K} {k i N : ℕ} {w : K}, k ≤ l → i ≤ j → j+2*(r*D) < N →
    Chart U V r s D c k → Value U V (r*k) N i w → w = 0

omit [CharZero K] in
theorem SideVanish.light (h : c*l ≤ D) : SideVanish K r s D c l j := by
  intro _ _ _ _ _ _ hk _ _ g
  exact (g.heavy.not_ge ((Nat.mul_le_mul_left _ hk).trans h)).elim

/-- The length controls the weight estimate. To test heavy points it suffices
to use any upper bound on the individual nonzero column multiplicities. -/
theorem PositiveSide.select_bounded [IsAlgClosed K] {l' : ℕ} (h : PositiveSide P Q H r s g M B p q u v l D c)
    (ha : a ≠ 0) (he : e ≠ 0)
    (hU : U = C a*reindex (mixed u v) (↑(r*D:ℕ)) 1 P)
    (hV : V = C e*reindex (mixed u v) (↑(s*D:ℕ)) 1 Q)
    (hw : Piece U V T W (r*B) N) (h₀ : (border T).rootMultiplicity 0 = r*q)
    (hj : Source U V (r*D) (s*D) c)
    (hq : 0 < q) (hb : q < B) (hi : i ≤ j) (ht : j+2*(r*D) < N)
    (hl : ((r*D:ℕ)+i-(s*D:ℕ):ℤ)*(r*l:ℕ) < (r*D:ℕ))
    (hs : SideVanish K r s D c l' j)
    (hmass : ∀ t : K, t ≠ 0 → (col H).rootMultiplicity t ≤ l') :
    Value U V (r*q) N i (entry W i (r*B-1)) := by
  have hr := h.degrees.left_pos
  have hm := Nat.mul_lt_mul_of_pos_left hb hr
  suffices Value (center 0 U) (center 0 V) (r*q) N i (entry W i (r*B-1)) by
    simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using this
  refine hw.select_local h₀ (Nat.mul_pos hr hq) hm (by omega) ?_
  intro t k w hne hk ho hv
  let m := (col H).rootMultiplicity t
  have hle : m ≤ l := h.col_order_le hne
  have hk' : k = r*m := by
    obtain ⟨α,_,hα,_,hf,_⟩ := h.powers
    rw [← ho,hU,map_mul,border_C,h.first.bound.border_reindex,hf]
    change (Polynomial.C a*col _).rootMultiplicity t = _
    rw [map_mul,map_pow,col_C,← mul_assoc,← map_mul,
      Polynomial.rootMultiplicity_mul (mul_ne_zero
        (Polynomial.C_ne_zero.mpr (mul_ne_zero ha hα)) (pow_ne_zero _ h.col_ne)),
      Polynomial.rootMultiplicity_C,order_pow h.col_ne,zero_add]
  clear ho
  subst k
  rcases lt_or_ge D (c*m) with hd|hd
  · have H' := h.chart (b := 1) h.col_ne (a := t) rfl hd
    apply hs (hmass t hne) hi ht _ hv
    rw [hU,hV,center,map_mul,map_mul,subst_C,subst_C]
    obtain ⟨J,hJ,hJac⟩ := H'.equation
    refine ⟨H'.left,H'.right,H'.coprime,H'.dp,H'.heavy,H'.bound,
      H'.first.C_mul ha,H'.second.C_mul he,_,mul_ne_zero (mul_ne_zero ha he) hJ,?_⟩
    rw [localJac_scale]
    unfold centerFace at hJac
    rw [hJac,← mul_assoc,← map_mul]
  obtain ⟨A,R,hR,hA,rfl⟩ := hv
  by_contra hn
  have hh := hR.weight hk hA (by omega) hn (hj.centered t) (by
    exact_mod_cast (show c*(r*m) ≤ r*D by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hd))
  rcases le_total ((↑(r*D:ℕ):ℤ)+i-↑(s*D:ℕ)) 0 with hneg|hpos
  · have := mul_nonpos_of_nonpos_of_nonneg hneg (Int.natCast_nonneg (r*m))
    have := Nat.mul_pos hr h.dp
    omega
  exact hl.not_ge (hh.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.mul_le_mul_left r hle) hpos))

theorem PositiveSide.select [IsAlgClosed K] (h : PositiveSide P Q H r s g M B p q u v l D c)
    (ha : a ≠ 0) (he : e ≠ 0)
    (hU : U = C a*reindex (mixed u v) (↑(r*D:ℕ)) 1 P)
    (hV : V = C e*reindex (mixed u v) (↑(s*D:ℕ)) 1 Q)
    (hw : Piece U V T W (r*B) N) (h₀ : (border T).rootMultiplicity 0 = r*q)
    (hj : Source U V (r*D) (s*D) c)
    (hq : 0 < q) (hb : q < B) (hi : i ≤ j) (ht : j+2*(r*D) < N)
    (hl : ((r*D:ℕ)+i-(s*D:ℕ):ℤ)*(r*l:ℕ) < (r*D:ℕ))
    (hs : SideVanish K r s D c l j) :
    Value U V (r*q) N i (entry W i (r*B-1)) :=
  h.select_bounded ha he hU hV hw h₀ hj hq hb hi ht hl hs (fun _ => h.col_order_le)

end J2
