module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictTransfer
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexTriangles
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.DoubleFaces
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.MateInvariance
import all HigherToposTheory.Chapter6.LTopEtaleDuality
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms

open CategoryTheory Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial
universe u
namespace HigherToposTheory.ShiftSection
open ProperGeometricMorphisms RelativeHomotopySequence
noncomputable section

/- HTT 6.3.5.13 (b″), p. 625. In the terminal shift comparison of
Keima Akasaka (Hub #4060, comment 8021263839), the two paths through
the square must be compared using the very same diagonal face. -/

set_option backward.isDefEq.respectTransparency false

variable {s t : Sq ⟶ Tops.{u}} {Φ : DoubleShape ⟶ Tops.{u}}
  {a : SpanIdx.{u + 2}} {r i : Δ[1] ⟶ Sq.{u + 2}} {A : Δ[2] ⟶ Sq.{u + 2}}

private structure ApexPath
    (d : ApexLeg Φ .mid (diagEdge ≫ s) (diagEdge ≫ t))
    (l : ApexLeg Φ a (r ≫ s) (r ≫ t)) (A : Δ[2] ⟶ Sq) where
  start : Edge d.x l.x
  src : Edge.CompStruct start l.first d.first
  dst : Edge.CompStruct start l.last d.last
  src_eq : src.simplex = SSet.yonedaEquiv (A ≫ s)
  dst_eq : dst.simplex = SSet.yonedaEquiv (A ≫ t)

private def readPath
    (d : ApexLeg Φ .mid (diagEdge ≫ s) (diagEdge ≫ t))
    (l : ApexLeg Φ a (r ≫ s) (r ≫ t))
    (h₂ : stdSimplex.δ 2 ≫ A = i) (h₀ : stdSimplex.δ 0 ≫ A = r)
    (h₁ : stdSimplex.δ 1 ≫ A = diagEdge) (hi : i ≫ s = i ≫ t) :
    ApexPath d l A := by
  let C := Tops.{u}
  let σ := SSet.yonedaEquiv (A ≫ s)
  let τ := SSet.yonedaEquiv (A ≫ t)
  have face (j : Fin 3) (b : Δ[1] ⟶ Sq) (h : stdSimplex.δ j ≫ A = b)
      (u : Sq ⟶ C) : C.δ j (SSet.yonedaEquiv (A ≫ u)) = SSet.yonedaEquiv (b ≫ u) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h]
  have h0 := (face 0 _ h₀ s).trans l.first_eq.symm
  have h1 := (face 1 _ h₁ s).trans d.first_eq.symm
  have h2 : C.δ 2 τ = C.δ 2 σ :=
    (face 2 _ h₂ t).trans ((congrArg SSet.yonedaEquiv hi.symm).trans (face 2 _ h₂ s).symm)
  have hs : C.δ 1 (C.δ 2 σ) = C.δ 1 (C.δ 1 σ) :=
    ConcreteCategory.congr_hom (C.δ_comp_δ (by decide : (1 : Fin 2) ≤ 1)) σ
  have ht : C.δ 0 (C.δ 2 σ) = C.δ 1 (C.δ 0 σ) :=
    ConcreteCategory.congr_hom (C.δ_comp_δ (by decide : (0 : Fin 2) ≤ 1)) σ
  exact ⟨⟨C.δ 2 σ, hs.trans ((congrArg (C.δ 1) h1).trans d.first.src_eq),
      ht.trans ((congrArg (C.δ 1) h0).trans l.first.src_eq)⟩,
    ⟨σ, rfl, h0, h1⟩, ⟨τ, h2, (face 0 _ h₀ t).trans l.last_eq.symm,
      (face 1 _ h₁ t).trans d.last_eq.symm⟩, rfl, rfl⟩

variable {d : ApexLeg Φ .mid (diagEdge ≫ s) (diagEdge ≫ t)}
  {l : ApexLeg Φ a (r ≫ s) (r ≫ t)}

private def FaceEquation {X Y D E : SSet.{u}}
    {i : X ⟶ Y} {p : Y ⟶ D} {k : Y ⟶ E} {d : X ⟶ D} {t : X ⟶ E} {e : D ⟶ E}
    (α : mapHomotopyCategory p ⋙ mapHomotopyCategory e ≅ mapHomotopyCategory k)
    (δ : mapHomotopyCategory d ⋙ mapHomotopyCategory e ≅ mapHomotopyCategory t)
    (S : mapHomotopyCategory i ⋙ mapHomotopyCategory p ≅ mapHomotopyCategory d)
    (U : mapHomotopyCategory i ⋙ mapHomotopyCategory k ≅ mapHomotopyCategory t) : Prop :=
  ∀ x, α.hom.app ((mapHomotopyCategory i).obj x) ≫ U.hom.app x =
    (mapHomotopyCategory e).map (S.hom.app x) ≫ δ.hom.app x

private def StrictTriangleIso {X Y D : SSet.{u}} {i : X ⟶ Y} {p : Y ⟶ D} {d : X ⟶ D}
    (S : mapHomotopyCategory i ⋙ mapHomotopyCategory p ≅ mapHomotopyCategory d) : Prop :=
  ∃ h : i ≫ p = d, S = (hoCompIso i p).symm ≪≫ eqToIso (congrArg mapHomotopyCategory h)

/-- The sibling's single tetrahedron equation, required only on the indicated
four faces. The source and target triangles are the specified restrictions. -/
private def ApexFaceLaw (p : ApexPath d l A) (b : Δ[1] ⟶ SpanShape) : Prop :=
  FourFaces Φ b a A s t →
    FaceEquation (legIso l.face) (legIso d.face) (legIso p.src) (legIso p.dst)

variable {c : ApexComparison s t}
  {m : ApexLeg c.cone .mid (diagEdge ≫ s) (diagEdge ≫ t)}
  (P : ApexPath m c.right down) (Q : ApexPath m c.left across)

private theorem pasteTriangles {X Y Z D E : SSet.{u}}
    {i : X ⟶ Y} {f : X ⟶ Z} {p : Y ⟶ D} {q : Z ⟶ D}
    {k : Y ⟶ E} {r : Z ⟶ E} {d : X ⟶ D} {t : X ⟶ E} {e : D ⟶ E}
    (α : mapHomotopyCategory p ⋙ mapHomotopyCategory e ≅ mapHomotopyCategory k)
    (β : mapHomotopyCategory q ⋙ mapHomotopyCategory e ≅ mapHomotopyCategory r)
    (δ : mapHomotopyCategory d ⋙ mapHomotopyCategory e ≅ mapHomotopyCategory t)
    (S : mapHomotopyCategory i ⋙ mapHomotopyCategory p ≅ mapHomotopyCategory d)
    (T : mapHomotopyCategory f ⋙ mapHomotopyCategory q ≅ mapHomotopyCategory d)
    (U : mapHomotopyCategory i ⋙ mapHomotopyCategory k ≅ mapHomotopyCategory t)
    (V : mapHomotopyCategory f ⋙ mapHomotopyCategory r ≅ mapHomotopyCategory t)
    (hp : FaceEquation α δ S U) (hq : FaceEquation β δ T V)
    (sp : StrictTriangleIso S) (sq : StrictTriangleIso T)
    (w : f ≫ q = i ≫ p) :
    Functor.whiskerLeft (mapHomotopyCategory i) (eqToIso
      (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp p e)) ≪≫ α).hom ≫
      (U ≪≫ V.symm).hom =
    (strictSquareIso (show f ≫ (q ≫ e) = i ≫ (p ≫ e) by
      rw [← Category.assoc, w, Category.assoc])).hom ≫
      Functor.whiskerLeft (mapHomotopyCategory f) (eqToIso
        (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp q e)) ≪≫ β).hom := by
  unfold FaceEquation at hp hq
  have hs : S ≪≫ T.symm = strictSquareIso w := by
    obtain ⟨_, hP⟩ := sp
    obtain ⟨_, hQ⟩ := sq
    rw [hP, hQ]
    ext x
    simp [strictSquareIso, hoCompIso]
  rw [← postcompSimplicialSquareIso_strictSquareIso w e, ← hs]
  ext x
  simp only [hoCompIso, postcompSimplicialSquareIso, NatTrans.comp_app, Functor.whiskerLeft_app,
    Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv,
    postcompSquareIso_hom_app, Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc]
  apply (cancel_mono (V.hom.app x)).1
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, hp, hq]
  rw [← Functor.map_comp_assoc _ (T.inv.app x), Iso.inv_hom_id_app,
    (mapHomotopyCategory e).map_id, Category.id_comp]

/-- The two strict triangle identifications are separate inputs. Their
common long edge determines the strict equality used by the mate. -/
private def StrictPath (p : ApexPath d l A) : Prop :=
  StrictTriangleIso (legIso p.src)

attribute [local irreducible] edgeInverseImage legIso
set_option backward.isDefEq.respectTransparency true in
private theorem strictApexPaste
    (lawP : ApexFaceLaw P horn₂₀.ι₀₂) (lawQ : ApexFaceLaw Q horn₂₀.ι₀₁)
    (hl : FourFaces c.cone horn₂₀.ι₀₁ .left across s t)
    (hr : FourFaces c.cone horn₂₀.ι₀₂ .right down s t)
    (hp : StrictPath P) (hq : StrictPath Q)
    (w : edgeInverseImage Q.start ≫ edgeInverseImage c.left.first =
      edgeInverseImage P.start ≫ edgeInverseImage c.right.first) :
    Functor.whiskerLeft (mapHomotopyCategory (edgeInverseImage P.start)) c.rightIso.hom ≫
      (legIso P.dst ≪≫ (legIso Q.dst).symm).hom =
    (strictSquareIso (show edgeInverseImage Q.start ≫
        (edgeInverseImage c.left.first ≫ edgeInverseImage (apex c.cone)) =
      edgeInverseImage P.start ≫
        (edgeInverseImage c.right.first ≫ edgeInverseImage (apex c.cone)) by
          rw [← Category.assoc, w, Category.assoc])).hom ≫
      Functor.whiskerLeft (mapHomotopyCategory (edgeInverseImage Q.start)) c.leftIso.hom := by
  unfold ApexComparison.rightIso ApexComparison.leftIso postLegIso
  have result := pasteTriangles (i := edgeInverseImage P.start) (f := edgeInverseImage Q.start)
    (p := edgeInverseImage c.right.first) (q := edgeInverseImage c.left.first)
    (k := edgeInverseImage c.right.last) (r := edgeInverseImage c.left.last)
    (d := edgeInverseImage m.first) (t := edgeInverseImage m.last)
    (e := edgeInverseImage (apex c.cone))
    (legIso c.right.face) (legIso c.left.face) (legIso m.face)
    (legIso P.src) (legIso Q.src) (legIso P.dst) (legIso Q.dst)
    (lawP hr) (lawQ hl) hp hq w
  exact result

private structure ApexPasting (s t : Sq ⟶ Tops.{u}) where
  cmp : ApexComparison s t
  mid : ApexLeg cmp.cone .mid (diagEdge ≫ s) (diagEdge ≫ t)
  right : ApexPath mid cmp.right down
  left : ApexPath mid cmp.left across
  fl : FourFaces cmp.cone horn₂₀.ι₀₁ .left across s t
  fr : FourFaces cmp.cone horn₂₀.ι₀₂ .right down s t

/-- Keep both paths and the comparison together, so neither the strict
identification nor the consumer can choose a different comparison. -/
private theorem compareApexPaths
    (hs : IsPushoutSquare s) (ht : IsPushoutSquare t)
    (hf : horiz 0 ≫ s = horiz 0 ≫ t) (hi : vert 0 ≫ s = vert 0 ≫ t) :
    Nonempty (ApexPasting s t) := by
  let : Tops.{u}.Quasicategory := quasicategory_LTop
  obtain ⟨Ψ, h₀, h₁, he, hl, hr, hd, fl, fr⟩ :=
    (comparePushouts hs ht hf hi).doubleFaces
  let c : ApexComparison s t :=
    ⟨Ψ, h₀, h₁, apexEquivalence he, readApexLeg Ψ hl, readApexLeg Ψ hr⟩
  let m := readApexLeg Ψ hd
  have a := squareTriangle_edges.{u + 2}
  have b := a.2.2.2
  let P := readPath m c.right b.1 b.2.1 b.2.2 hi
  let Q := readPath m c.left a.1 a.2.1 a.2.2.1 hf
  exact ⟨⟨c, m, P, Q, fl, fr⟩⟩

private theorem compareApexMate (z : ApexPasting s t)
    (lawP : ApexFaceLaw z.right horn₂₀.ι₀₂) (lawQ : ApexFaceLaw z.left horn₂₀.ι₀₁)
    (hp : StrictPath z.right) (hq : StrictPath z.left)
    (w : edgeInverseImage z.left.start ≫ edgeInverseImage z.cmp.left.first =
      edgeInverseImage z.right.start ≫ edgeInverseImage z.cmp.right.first) :
    IsLeftAdjointableSquare (strictSquareIso w) ↔
      IsLeftAdjointableSquare (legIso z.right.dst ≪≫ (legIso z.left.dst).symm) :=
  isLeftAdjointableSquare_of_strict_postcomp_conj w z.cmp.equiv z.cmp.rightIso z.cmp.leftIso
    (legIso z.right.dst ≪≫ (legIso z.left.dst).symm)
    (strictApexPaste (c := z.cmp) (m := z.mid) z.right z.left lawP lawQ z.fl z.fr hp hq w)

end
end HigherToposTheory.ShiftSection
