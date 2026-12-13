module

public import J2.Crossing.Row

/-!
# Numerical data and their polynomial witnesses

Only necessary conditions are collected. An edge may have nontrivial
predecessors, so the crossing endpoints need only satisfy M+B ≤ g.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

/-- Integer constraints used to bound the initial local charts. -/
structure EdgeData (g M B u v D c k : ℕ) : Prop where
  limit : M+B ≤ g
  above : B < M
  height : 3 ≤ B
  pos : 0 < v
  slope : v < u
  primitive : Nat.Coprime u v
  weight : D = u*B-v*M
  lower : u ≤ D
  sum : c = u-v
  divides : D ∣ M-B
  first : c*(M%u) < D
  heavy : D < c*k
  multiple : u*k ≤ M

/-- The chosen nonzero root of an actual common base and the initial face pair. -/
structure Branch {K : Type*} [Field K] (P Q H : Plane K) (z : K)
    (g r s M B u v D c k : ℕ) : Prop where
  minimal : MinBad P Q
  degrees : DegreeData P.totalDegree Q.totalDegree g r s
  edge : EdgeData g M B u v D c k
  crossing : Crossing P r M B u v
  base_ne : H ≠ 0
  homogeneous : IsWeightedHomogeneous (mixed u v) H D
  leading_left : Top (mixed u v) P (↑(r*D : ℕ))
  leading_right : Top (mixed u v) Q (↑(s*D : ℕ))
  powers : ∃ α β : K, α ≠ 0 ∧ β ≠ 0 ∧
    face (mixed u v) (↑(r*D : ℕ)) P = C α * H^r ∧
    face (mixed u v) (↑(s*D : ℕ)) Q = C β * H^s
  root_ne : z ≠ 0
  order : (row H).rootMultiplicity z = k

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}
  {r s M B g u v D c k A : ℕ}

theorem EdgeData.up (h : EdgeData g M B u v D c k) : 0 < u := h.pos.trans h.slope
theorem EdgeData.dp (h : EdgeData g M B u v D c k) : 0 < D := h.up.trans_le h.lower
theorem EdgeData.cp (h : EdgeData g M B u v D c k) : 0 < c := by
  rw [h.sum]; exact Nat.sub_pos_of_lt h.slope
theorem EdgeData.kp (h : EdgeData g M B u v D c k) : 0 < k :=
  Nat.pos_of_ne_zero fun hz => by have := h.heavy; simp [hz] at this

theorem Crossing.branch (h : Crossing P r M B u v) (hk : MinBad P Q)
    (hd : DegreeData P.totalDegree Q.totalDegree g r s)
    (hbound : M+B ≤ g) (hcop : Nat.Coprime u v) :
    ∃ H : Plane K, ∃ (z : K) (D c k : ℕ), Branch P Q H z g r s M B u v D c k := by
  have hv : 0 < v := by exact_mod_cast h.vp
  have hle := hk.mixed_lower hd h.up h.top.bound
  have hpos := h.up.trans_le hle
  have huv : v < u := by exact_mod_cast slope_lt h.vp h.above hpos
  let D := u*B-v*M
  have heq : (D:ℤ) = (u:ℤ)*B-v*M := by
    have hle : v*M ≤ u*B := by exact_mod_cast (sub_pos.mp hpos).le
    rw [show D = _ from rfl,Nat.cast_sub hle,Nat.cast_mul,Nat.cast_mul]
  have hd' : 0 < D := by omega
  obtain ⟨H,α,β,hn,hw,_,ht,hα,hβ,he,hq,hf⟩ := h.mother hk hd
  have ha := hk.keller.aux h.top (mul_pos (Nat.cast_pos.mpr hd.left_pos) hpos)
    (by rw [mixed_zero,mixed_one]; omega)
  rw [he] at ha
  rw [← heq] at hw
  obtain ⟨z,hz,hk',hM,hfirst⟩ := h.heavy hd.left_pos huv hd' heq hcop hw hn
    (ha.of_power hn hα hd.left_pos) ht hα he
  obtain ⟨_,_,h₂,hB,_,_⟩ := h.endpoint hk hd h.above
  have hp := h.top
  rw [← heq,← Nat.cast_mul] at hp hq he hf
  exact ⟨H,z,D,u-v,_,hk,hd,⟨hbound,h.above,by omega,hv,huv,hcop,rfl,by omega,rfl,
    h.dvd hk hd hcop,hfirst,hk',hM⟩,h,hn,hw,hp,hq,⟨α,β,hα,hβ,he,hf⟩,hz,rfl⟩

theorem Centered.branch {M₀ B₀ : ℕ} (h : Centered P Q r s A B₀ M₀) :
    ∃ H : Plane K, ∃ (z : K) (M B u v D c k : ℕ),
      Branch P Q H z (A+B₀) r s M B u v D c k := by
  obtain ⟨M,B,_,_,hc,hM,hB⟩ := h.crossing
  obtain ⟨u,v,hcop,hc'⟩ := hc.primitive
  obtain ⟨H,z,D,c,k,hb⟩ :=
    hc'.branch h.minimal h.data (add_le_add (hM.trans h.le) hB) hcop
  exact ⟨H,z,M,B,u,v,D,c,k,hb⟩

theorem MinBad.branch (h : MinBad P Q) :
    ∃ P' Q' H : Plane K, ∃ (z : K) (g r s M B u v D c k : ℕ),
      Branch P' Q' H z g r s M B u v D c k ∧
      P'.totalDegree = P.totalDegree ∧ Q'.totalDegree = Q.totalDegree := by
  obtain ⟨F,G,r,s,A,B,M,hc,hf,hg⟩ := h.centered
  obtain ⟨H,z,M',B',u,v,D,c,k,hb⟩ := hc.branch
  exact ⟨F,G,H,z,A+B,r,s,M',B',u,v,D,c,k,hb,hf,hg⟩

end J2
