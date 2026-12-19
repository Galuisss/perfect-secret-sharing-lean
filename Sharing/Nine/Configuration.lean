import Sharing.Nine.Parity

/-! Normalization of the two seven-point configurations used in the parity obstruction. -/
namespace Sharing.Nine

structure SevenPoint (A B C S U V W : Type*) where
  t : A → B → C → S
  u : A → B → U
  v : A → C → V
  w : B → C → W
  fromU : U → C → S
  fromV : V → B → S
  fromW : W → A → S
  factorU : ∀ a b c, t a b c = fromU (u a b) c
  factorV : ∀ a b c, t a b c = fromV (v a c) b
  factorW : ∀ a b c, t a b c = fromW (w b c) a
  injectU : ∀ c, Function.Injective (fun u => fromU u c)
  injectV : ∀ b, Function.Injective (fun v => fromV v b)
  injectW : ∀ a, Function.Injective (fun w => fromW w a)
  bijX : ∀ b c, Function.Bijective (fun a => t a b c)
  bijY : ∀ a c, Function.Bijective (fun b => t a b c)
  bijZ : ∀ a b, Function.Bijective (fun c => t a b c)

namespace SevenPoint

variable {A B C S U V W : Type*}
  (Q : SevenPoint A B C S U V W) (a₀ : A) (b₀ : B) (c₀ : C)

noncomputable section

private def eX : A ≃ S := Equiv.ofBijective (fun a => Q.t a b₀ c₀) (Q.bijX b₀ c₀)
private def eY : B ≃ S := Equiv.ofBijective (fun b => Q.t a₀ b c₀) (Q.bijY a₀ c₀)
private def eZ : C ≃ S := Equiv.ofBijective (Q.t a₀ b₀) (Q.bijZ a₀ b₀)

private def o := Q.t a₀ b₀ c₀
private def X := (Q.eX b₀ c₀).symm
private def Y := (Q.eY a₀ c₀).symm
private def Z := (Q.eZ a₀ b₀).symm

@[simp] private theorem Xo : Q.X b₀ c₀ (Q.o a₀ b₀ c₀) = a₀ :=
  (Q.eX b₀ c₀).symm_apply_apply a₀

@[simp] private theorem Yo : Q.Y a₀ c₀ (Q.o a₀ b₀ c₀) = b₀ :=
  (Q.eY a₀ c₀).symm_apply_apply b₀

@[simp] private theorem Zo : Q.Z a₀ b₀ (Q.o a₀ b₀ c₀) = c₀ :=
  (Q.eZ a₀ b₀).symm_apply_apply c₀

private def nt (x y z : S) := Q.t (Q.X b₀ c₀ x) (Q.Y a₀ c₀ y) (Q.Z a₀ b₀ z)

@[simp] private theorem ntX (x : S) :
    Q.nt a₀ b₀ c₀ x (Q.o a₀ b₀ c₀) (Q.o a₀ b₀ c₀) = x := by
  simp only [nt, Q.Yo, Q.Zo]
  exact (Q.eX b₀ c₀).apply_symm_apply x

@[simp] private theorem ntY (y : S) :
    Q.nt a₀ b₀ c₀ (Q.o a₀ b₀ c₀) y (Q.o a₀ b₀ c₀) = y := by
  simp only [nt, Q.Xo, Q.Zo]
  exact (Q.eY a₀ c₀).apply_symm_apply y

@[simp] private theorem ntZ (z : S) :
    Q.nt a₀ b₀ c₀ (Q.o a₀ b₀ c₀) (Q.o a₀ b₀ c₀) z = z := by
  simp only [nt, Q.Xo, Q.Yo]
  exact (Q.eZ a₀ b₀).apply_symm_apply z

def normalized : NormalizedTernary S where
  origin := Q.o a₀ b₀ c₀
  value := Q.nt a₀ b₀ c₀
  axisX := Q.ntX a₀ b₀ c₀
  axisY := Q.ntY a₀ b₀ c₀
  axisZ := Q.ntZ a₀ b₀ c₀
  throughXY x y z := by
    let xy := Q.nt a₀ b₀ c₀ x y (Q.o a₀ b₀ c₀)
    have hu : Q.u (Q.X b₀ c₀ x) (Q.Y a₀ c₀ y) = Q.u (Q.X b₀ c₀ xy) b₀ := by
      apply Q.injectU c₀
      dsimp only
      rw [← Q.factorU, ← Q.factorU]
      calc
        _ = xy := by simp [xy, nt]
        _ = _ := ((Q.eX b₀ c₀).apply_symm_apply xy).symm
    change Q.nt a₀ b₀ c₀ x y z = Q.nt a₀ b₀ c₀ xy (Q.o a₀ b₀ c₀) z
    simp only [nt, Q.Yo, Q.factorU, hu]
  throughYZ x y z := by
    let yz := Q.nt a₀ b₀ c₀ (Q.o a₀ b₀ c₀) y z
    have hw : Q.w (Q.Y a₀ c₀ y) (Q.Z a₀ b₀ z) = Q.w (Q.Y a₀ c₀ yz) c₀ := by
      apply Q.injectW a₀
      dsimp only
      rw [← Q.factorW, ← Q.factorW]
      calc
        _ = yz := by simp [yz, nt]
        _ = _ := ((Q.eY a₀ c₀).apply_symm_apply yz).symm
    change Q.nt a₀ b₀ c₀ x y z = Q.nt a₀ b₀ c₀ x yz (Q.o a₀ b₀ c₀)
    simp only [nt, Q.Zo, Q.factorW, hw]
  throughXZ x y z := by
    let xz := Q.nt a₀ b₀ c₀ x (Q.o a₀ b₀ c₀) z
    have hv : Q.v (Q.X b₀ c₀ x) (Q.Z a₀ b₀ z) = Q.v (Q.X b₀ c₀ xz) c₀ := by
      apply Q.injectV b₀
      dsimp only
      rw [← Q.factorV, ← Q.factorV]
      calc
        _ = xz := by simp [xz, nt]
        _ = _ := ((Q.eX b₀ c₀).apply_symm_apply xz).symm
    change Q.nt a₀ b₀ c₀ x y z = Q.nt a₀ b₀ c₀ xz y (Q.o a₀ b₀ c₀)
    simp only [nt, Q.Zo, Q.factorV, hv]
  sectionX y z :=
    (Q.bijX (Q.Y a₀ c₀ y) (Q.Z a₀ b₀ z)).2.comp (Q.eX b₀ c₀).symm.surjective

private theorem labelU (x y : S) :
    Q.fromU (Q.u (Q.X b₀ c₀ x) (Q.Y a₀ c₀ y)) c₀ = (Q.normalized a₀ b₀ c₀).plus x y := by
  rw [← Q.factorU]
  change _ = Q.nt a₀ b₀ c₀ x y (Q.o a₀ b₀ c₀)
  simp [nt]

private theorem labelV (x z : S) :
    Q.fromV (Q.v (Q.X b₀ c₀ x) (Q.Z a₀ b₀ z)) b₀ = (Q.normalized a₀ b₀ c₀).plus x z := by
  rw [← Q.factorV, ← (Q.normalized a₀ b₀ c₀).xz]
  change _ = Q.nt a₀ b₀ c₀ x (Q.o a₀ b₀ c₀) z
  simp [nt]

private theorem labelW (y z : S) :
    Q.fromW (Q.w (Q.Y a₀ c₀ y) (Q.Z a₀ b₀ z)) a₀ = (Q.normalized a₀ b₀ c₀).plus y z := by
  rw [← Q.factorW, ← (Q.normalized a₀ b₀ c₀).yz]
  change _ = Q.nt a₀ b₀ c₀ (Q.o a₀ b₀ c₀) y z
  simp [nt]

/-- Collinearity of the three pair points makes doubling vanish. -/
theorem fano_doubles (join : U → V → W)
    (hj : ∀ a b c, Q.w b c = join (Q.u a b) (Q.v a c)) (x : S) :
    (Q.normalized a₀ b₀ c₀).plus x x = (Q.normalized a₀ b₀ c₀).origin := by
  let T := Q.normalized a₀ b₀ c₀
  let : AddCommGroup S := T.group
  let a := Q.X b₀ c₀ (-x)
  let b := Q.Y a₀ c₀ x
  let c := Q.Z a₀ b₀ x
  have hu : Q.u a b = Q.u a₀ b₀ := by
    apply Q.injectU c₀
    dsimp only
    rw [show Q.fromU (Q.u a b) c₀ = -x + x from Q.labelU a₀ b₀ c₀ (-x) x,
      neg_add_cancel, ← Q.factorU]
    rfl
  have hv : Q.v a c = Q.v a₀ c₀ := by
    apply Q.injectV b₀
    dsimp only
    rw [show Q.fromV (Q.v a c) b₀ = -x + x from Q.labelV a₀ b₀ c₀ (-x) x,
      neg_add_cancel, ← Q.factorV]
    rfl
  have hw : Q.w b c = Q.w b₀ c₀ := by rw [hj a b c, hj a₀ b₀ c₀, hu, hv]
  change T.plus x x = T.origin
  rw [← Q.labelW a₀ b₀ c₀ x x]
  change Q.fromW (Q.w b c) a₀ = Q.t a₀ b₀ c₀
  rw [hw, ← Q.factorW]

/-- Independence of the three pair points makes doubling surjective. -/
theorem nonfano_doubles
    (hj : ∀ u v w, ∃ a b c, Q.u a b = u ∧ Q.v a c = v ∧ Q.w b c = w) :
    Function.Surjective (fun x : S => (Q.normalized a₀ b₀ c₀).plus x x) := by
  let T := Q.normalized a₀ b₀ c₀
  let : AddCommGroup S := T.group
  intro s
  obtain ⟨b₁,hb₁⟩ := (Q.bijY a₀ c₀).2 s
  obtain ⟨a,b,c,hu,hv,hw⟩ := hj (Q.u a₀ b₀) (Q.v a₀ c₀) (Q.w b₁ c₀)
  let x := Q.eX b₀ c₀ a
  let y := Q.eY a₀ c₀ b
  let z := Q.eZ a₀ b₀ c
  have hx : Q.X b₀ c₀ x = a := (Q.eX b₀ c₀).symm_apply_apply a
  have hy : Q.Y a₀ c₀ y = b := (Q.eY a₀ c₀).symm_apply_apply b
  have hz : Q.Z a₀ b₀ z = c := (Q.eZ a₀ b₀).symm_apply_apply c
  have hU : x + y = 0 := by
    change T.plus x y = Q.t a₀ b₀ c₀
    rw [← Q.labelU a₀ b₀ c₀ x y, hx, hy, hu, ← Q.factorU]
  have hV : x + z = 0 := by
    change T.plus x z = Q.t a₀ b₀ c₀
    rw [← Q.labelV a₀ b₀ c₀ x z, hx, hz, hv, ← Q.factorV]
  have he : y = z := add_left_cancel (hU.trans hV.symm)
  have he' : T.plus y z = s := by
    change (Q.normalized a₀ b₀ c₀).plus y z = s
    rw [← Q.labelW a₀ b₀ c₀ y z, hy, hz, hw, ← Q.factorW]
    exact hb₁
  exact ⟨y, by simpa only [← he] using he'⟩

end
end SevenPoint
end Sharing.Nine
