module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexPaste
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexTriangles
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.DoubleFaces
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictTransfer
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TetrahedronIso
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms

/-!
HTT 6.3.5.13 (b″), p. 625. In the terminal shift comparison of Keima
Akasaka (Hub #4060, comment 8021263839), both paths use the same
diagonal face of the double cone.
-/

open CategoryTheory Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial
universe u
namespace HigherToposTheory.ShiftSection
open ProperGeometricMorphisms RelativeHomotopySequence

private theorem faceEquation_of_iso {X Y D E : SSet.{u}}
    {i : X ⟶ Y} {p : Y ⟶ D} {k : Y ⟶ E} {d : X ⟶ D} {t : X ⟶ E} {e : D ⟶ E}
    (α : mapHomotopyCategory p ⋙ mapHomotopyCategory e ≅ mapHomotopyCategory k)
    (δ : mapHomotopyCategory d ⋙ mapHomotopyCategory e ≅ mapHomotopyCategory t)
    (S : mapHomotopyCategory i ⋙ mapHomotopyCategory p ≅ mapHomotopyCategory d)
    (U : mapHomotopyCategory i ⋙ mapHomotopyCategory k ≅ mapHomotopyCategory t)
    (h : Functor.associator (mapHomotopyCategory i) (mapHomotopyCategory p)
        (mapHomotopyCategory e) ≪≫ Functor.isoWhiskerLeft (mapHomotopyCategory i) α ≪≫ U =
      Functor.isoWhiskerRight S (mapHomotopyCategory e) ≪≫ δ) :
    FaceEquation α δ S U := by
  intro x
  have hx := NatTrans.congr_app (congrArg Iso.hom h) x
  simpa only [Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Category.id_comp, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app] using hx

variable {s t : Sq ⟶ Tops.{u}}

/-- Evaluate the tetrahedron on the four prescribed faces of the path. -/
private theorem apexFaceLaw_of_path
    {Φ : DoubleShape ⟶ Tops.{u}} {a : SpanIdx.{u + 2}}
    {r : Δ[1] ⟶ Sq.{u + 2}} {A : Δ[2] ⟶ Sq.{u + 2}}
    {d : ApexLeg Φ .mid (diagEdge ≫ s) (diagEdge ≫ t)}
    {l : ApexLeg Φ a (r ≫ s) (r ≫ t)}
    (p : ApexPath d l A) (b : Δ[1] ⟶ SpanShape) : ApexFaceLaw p b := by
  rintro ⟨h₀, h₁, h₂, h₃⟩
  exact faceEquation_of_iso (legIso l.face) (legIso d.face) (legIso p.src) (legIso p.dst) (
    tetrahedronIso_of_map l.face d.face p.dst p.src (doubleSimplex b ≫ Φ)
    (l.face_eq.trans (congrArg SSet.yonedaEquiv h₀.symm))
    (d.face_eq.trans (congrArg SSet.yonedaEquiv h₁.symm))
    (p.dst_eq.trans (congrArg SSet.yonedaEquiv h₂.symm))
    (p.src_eq.trans (congrArg SSet.yonedaEquiv h₃.symm)))

/-- Both horns of the given pasting use its original middle leg. The
strict source identifications and their commutativity witness stay explicit. -/
private theorem compareApexMate_of_strictPaths (z : ApexPasting s t)
    (hp : StrictPath z.right) (hq : StrictPath z.left)
    (w : edgeInverseImage z.left.start ≫ edgeInverseImage z.cmp.left.first =
      edgeInverseImage z.right.start ≫ edgeInverseImage z.cmp.right.first) :
    IsLeftAdjointableSquare (strictSquareIso w) ↔
      IsLeftAdjointableSquare (legIso z.right.dst ≪≫ (legIso z.left.dst).symm) :=
  compareApexMate z (apexFaceLaw_of_path z.right horn₂₀.ι₀₂)
    (apexFaceLaw_of_path z.left horn₂₀.ι₀₁) hp hq w

end HigherToposTheory.ShiftSection
