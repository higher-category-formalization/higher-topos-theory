module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictPathApply
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexFaceApply
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexPaste
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexTriangles
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.DoubleFaces
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictWitness
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictTransfer
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictMate
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSpan
import all HigherToposTheory.Chapter6.LTopPushouts
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms

/-!
HTT 6.3.5.13 (b″), p. 625. Terminal shift comparison following Keima Akasaka
(Hub #4060, comment 8021263839). Transfer the strict mate along the common
span, keeping both triangles of the target pushout.
-/

open CategoryTheory Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial
universe u
namespace HigherToposTheory.ShiftSection
open EtaleTransition ProperGeometricMorphisms RelativeHomotopySequence

set_option backward.isDefEq.respectTransparency false

/-- Equality of the two simplices identifies the sides, common diagonal and
fillers simultaneously, even when their vertices were read from different cones. -/
private theorem legMate_of_simplex_eq
    {x y z v x' y' z' v' : Tops.{u} _⦋0⦌}
    {i : Edge x y} {k : Edge y v} {g : Edge x z} {r : Edge z v} {d : Edge x v}
    {i' : Edge x' y'} {k' : Edge y' v'} {g' : Edge x' z'} {r' : Edge z' v'} {d' : Edge x' v'}
    (P : Edge.CompStruct i k d) (Q : Edge.CompStruct g r d)
    (D : Edge.CompStruct i' k' d') (A : Edge.CompStruct g' r' d')
    (hp : P.simplex = D.simplex) (hq : Q.simplex = A.simplex)
    (hm : IsLeftAdjointableSquare (legIso P ≪≫ (legIso Q).symm)) :
    IsLeftAdjointableSquare (legIso D ≪≫ (legIso A).symm) := by
  have hi := P.d₂.symm.trans ((congrArg (Tops.δ 2) hp).trans D.d₂)
  have hk := P.d₀.symm.trans ((congrArg (Tops.δ 0) hp).trans D.d₀)
  have hd := P.d₁.symm.trans ((congrArg (Tops.δ 1) hp).trans D.d₁)
  have hg := Q.d₂.symm.trans ((congrArg (Tops.δ 2) hq).trans A.d₂)
  have hr := Q.d₀.symm.trans ((congrArg (Tops.δ 0) hq).trans A.d₀)
  have hx := i.src_eq.symm.trans ((congrArg (Tops.δ 1) hi).trans i'.src_eq)
  have hy := i.tgt_eq.symm.trans ((congrArg (Tops.δ 0) hi).trans i'.tgt_eq)
  have hz := g.tgt_eq.symm.trans ((congrArg (Tops.δ 0) hg).trans g'.tgt_eq)
  have hv := d.tgt_eq.symm.trans ((congrArg (Tops.δ 0) hd).trans d'.tgt_eq)
  subst x y z v
  obtain rfl := Edge.ext hi
  obtain rfl := Edge.ext hk
  obtain rfl := Edge.ext hd
  obtain rfl := Edge.ext hg
  obtain rfl := Edge.ext hr
  cases P
  cases Q
  cases D
  cases A
  cases hp
  cases hq
  exact hm

/-- Every pushout on the same initial span inherits the mate for its own
down and across simplices. -/
private theorem spanApexMate
    {X Y M D : LTopStrict.{u}}
    {g : X.val.1 ⟶ Y.val.1} {i : X.val.1 ⟶ M.val.1}
    {r : Y.val.1 ⟶ D.val.1} {k : M.val.1 ⟶ D.val.1}
    (hg : IsInverseImageFunctor g) (hi : IsInverseImageFunctor i)
    (hr : IsInverseImageFunctor r) (hk : IsInverseImageFunctor k) (w : g ≫ r = i ≫ k)
    {t : Sq ⟶ Tops.{u}}
    (hs : IsPushoutSquare (lTopSquare hg hi hr hk w)) (ht : IsPushoutSquare t)
    (hf : horiz 0 ≫ lTopSquare hg hi hr hk w = horiz 0 ≫ t)
    (hv : vert 0 ≫ lTopSquare hg hi hr hk w = vert 0 ≫ t)
    (hm : IsLeftAdjointableSquare (p' := g) (q' := i) (p := k) (q := r)
      (eqToIso (strictComm w)))
    {a b c e : Tops.{u} _⦋0⦌}
    {j : Edge a b} {l : Edge b e} {f : Edge a c} {p : Edge c e} {d : Edge a e}
    (P : Edge.CompStruct j l d) (Q : Edge.CompStruct f p d)
    (hp : P.simplex = SSet.yonedaEquiv (down ≫ t))
    (hq : Q.simplex = SSet.yonedaEquiv (across ≫ t)) :
    IsLeftAdjointableSquare (legIso P ≪≫ (legIso Q).symm) := by
  obtain ⟨z⟩ := compareApexPaths hs ht hf hv
  exact legMate_of_simplex_eq z.right.dst z.left.dst P Q
    (z.right.dst_eq.trans hp.symm) (z.left.dst_eq.trans hq.symm)
    (compareApexMate_lTopSquare hg hi hr hk w z hm
      (apexFaceLaw_of_path z.right horn₂₀.ι₀₂)
      (apexFaceLaw_of_path z.left horn₂₀.ι₀₁))

/-- The moving span transport supplies the pushout and the strict mate
with the very same equality. Leave the destination fillers available to
the prism comparison. -/
private theorem EtaleSquareSpanTransport.apexMate
    {t₀ : Sq ⟶ Tops.{u}} (E : EtaleSquareSpanTransport t₀) (ht : IsPushoutSquare t₀)
    {a b c e : Tops.{u} _⦋0⦌}
    {j : Edge a b} {l : Edge b e} {f : Edge a c} {p : Edge c e} {d : Edge a e}
    (P : Edge.CompStruct j l d) (Q : Edge.CompStruct f p d)
    (hp : P.simplex = SSet.yonedaEquiv (down ≫ E.sq.t'))
    (hq : Q.simplex = SSet.yonedaEquiv (across ≫ E.sq.t')) :
    IsLeftAdjointableSquare (legIso P ≪≫ (legIso Q).symm) := by
  let s := E.span.transport
  exact spanApexMate (X := .of s.π.targetTopos) (Y := .of s.ρ.targetTopos)
    (M := .of s.hM) (D := .of s.ρ.sourceTopos)
    (.of_geometricMorphism E.span.f) s.hi (.of_geometricMorphism s.ρ) s.hk s.w
    s.hpo (E.sq.isPushout ht) E.horiz_match E.vert_match s.hmate P Q hp hq

/-- The canonical comparison uses these same two simplices definitionally. -/
private theorem EtaleSquareSpanTransport.isLeftAdjointable
    {t₀ : Sq ⟶ Tops.{u}} (E : EtaleSquareSpanTransport t₀) (ht : IsPushoutSquare t₀) :
    IsLeftAdjointableLTopSquare E.sq.t' :=
  E.apexMate ht (lTopSqDownComp E.sq.t') (lTopSqAcrossComp E.sq.t') rfl rfl

end HigherToposTheory.ShiftSection
