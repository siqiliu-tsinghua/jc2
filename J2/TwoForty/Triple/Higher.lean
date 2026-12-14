module

public import J2.TwoForty.Triple.Quiet
public import J2.GD.TerminalGap
public import J2.Residue.Detection

/-! # Three centered tests on the conjugate side -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q G : Plane K} {f g : Polynomial K} {a z β J v : K} {p : ℕ}

/-- At the triple root, the only term on the threshold is the third
power. Its leading residue vanishes by the terminal power gap. -/
theorem Point.forty_five (h : Point P Q J g z 0 β) (hg : Fits G z 0 β)
    (hv : Value (P^3) (G^2*Q^3) 36 512 45 v) : v = 0 := by
  obtain ⟨t,ht,L,hw,hl⟩ := hg.lead
  obtain ⟨W,hw'⟩ := hg.low
  have h₁ : zoom 1 1 (G^2) = x K^2*W^2 := by rw [map_pow,hw',mul_pow]
  have h₂ : view z 0 β (G^2) = x K^(2*2+10)*L^2 := by rw [map_pow,hw,mul_pow,← pow_mul]
  have ht' := h.read (p := 3) (by decide) (by decide) (by decide)
    hv h₁ (j := 30) rfl (by decide)
  have hx := ht'.zoom_to (by decide) h.tie.ap h.tie.bp
    (h.tie.first.inward_power 3) (h.weight h₁ (d := 10) h₂ 3) (M := 1) (j := 0) rfl (by decide)
  have hA : Cluster.focus 5 2 (3*9) ((stage z 0 β 12 P)^3) = (corner z 0 β 12 9 P)^3 := by
    rw [Cluster.focus,Nat.cast_mul,show -((↑(5:ℕ):ℤ)*(↑(3:ℕ)*↑(9:ℕ))) =
      (↑(3:ℕ):ℤ)*(-(↑(5:ℕ)*↑(9:ℕ))) by ring,h.tie.first.reindex_pow]
    rfl
  rw [hA] at hx
  let A := border (corner z 0 β 12 9 P)
  let B := border (corner z 0 β 16 12 Q)
  let R := (border L)^2*(B^3-A^4)
  obtain ⟨_,u⟩ := h.form
  have hd : A.natDegree+(B^3-A^4).natDegree = (3-1)*B.natDegree+1 :=
    (u.power_gap (by decide) (by decide) (by decide) (mul_ne_zero (by norm_num) h.jn)).2
  have hR : R.natDegree ≤ 18 := by
    apply (natDegree_mul_le ..).trans
    rw [natDegree_pow,hl,natDegree_C_mul ht,natDegree_X]
    have ha : A.natDegree = 9 := u.da
    have hb : B.natDegree = 12 := u.db
    omega
  apply (hx.detect (R := R) (by decide) (by decide) (by rw [map_pow,natDegree_pow,u.da])
    _ (by omega)).mpr (by omega)
  rw [map_pow,map_mul,map_pow,map_pow]
  change A^3 ∣ border L^2*B^3-R
  exact ⟨border L^2*A,by unfold R;ring⟩

theorem Frame.power_test (h : Frame P Q a J f) (t : Test G a)
    (ho : Point P Q J g z 0 β) (hg : Fits G z 0 β)
    (hp : 0 < p) (hm : p ≤ 3) :
    Value ((center a P)^p) ((center a G)^2*(center a Q)^p) (p*12) 512 (12*p+9) 0 := by
  have he : p*36 = p*12+(p*12+p*12) := by omega
  have hn : MonicY (P^p) (p*12+(p*12+p*12)) := he ▸ h.monicY.pow p
  have ht : Bound ordinary (P^p) (↑(p*12+(p*12+p*12):ℕ)) := (h.first.pow p).mono (by omega)
  obtain ⟨v,w,hv,hw,hb⟩ := balanced (d := 6+p*48) (i := 12*p+9) h.nz (by omega) hn ht
    (by rw [map_pow,h.left.first,← pow_mul,mul_comm 12]) (h.left.parity.pow p)
    (((t.bound.pow 2).mul (h.second.pow p)).mono (by omega)) ((t.odd.pow 2).mul (h.right.parity.pow p))
    (by omega) (by omega) (by unfold Nat.ModEq;omega)
  have hz : v = 0 := by
    rcases hm.eq_or_lt with rfl|hm
    · exact ho.forty_five hg hv
    exact ho.zero (L := 1) (i := 12*p+9) hg hp hm.le (by decide : 2 ≤ 3) (by omega)
      (by omega) (by simpa using hv)
  have hw' : w = 0 := by linear_combination (hb-hz)/2
  simpa only [map_mul,map_pow,hw'] using hw

end J2.TwoForty.First
