module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CornerEdge
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellDiagonal
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellVertical
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LiftedCell
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ClassifierEdgeUnit
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.VertexUnit
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposeVertex
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposedTriangle
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportMate
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportInvert
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ClassifierRight
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TriangleBoundary
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import all HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.StraighteningJoinedSimplices
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter6.UniversalFiberTransport

/-!
HTT 6.3.5.13 (b″), pp. 623–626. Coherent identification on objects and arrows of
`CellCorners.fiberCornerFunctor` and `CellCorners.rowCornerFunctor` with any genuine
classifier reader `Φ` on the corners of Lurie's terminal shift square, following
Keima Akasaka (`@Yonoha`), Hub #4060 comment 8021263839.

Given a universal-fiber reader `(D, hD : ReadsUniversalFiberEdges χ a D)` and a functor
`Φ : HomotopyCategory A ⥤ HomotopyCategory (modelAt χ a)` satisfying the vertex and edge
reader equations (`readModelPoint` on `SSet.const y ≫ j` and `fiberReadTypedEdge`),
`fiberCornerReaderIso` constructs a natural isomorphism `fiberCornerFunctor χ hf a pb ≅ Φ`
whose components at `HomotopyCategory.mk y` are `fiberCornerObjIso ... y ≪≫ eqToIso _`.
Specializing to `(node e k i, rowPoint q e k g w i)` yields `rowCornerReaderIso` on each
corner `(k, g, w, i)`, deduces `Φ.IsEquivalence` from `isEquivalence_rowCornerFunctor`
under `(hq, he)`, and supplies the conjugation and upper-face substitution rules aligning
`(rowCornerFunctor ...).map (w.app (.mk y))` on `rowCornerObjIso` with `Φ.map (w.app (.mk y))`
for `ShiftReturn.CornerFaces`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory.ShiftSection

open IntervalCorrespondence PointwiseKanExtension BicartesianDualClassification
open ProperGeometricMorphisms
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ### General natural-isomorphism construction on `HomotopyCategory` and chart conjugation -/

section
variable {K : SSet.{v}} {D : Type*} [Category* D]

/-- Build a natural isomorphism `F ≅ G` out of `HomotopyCategory K` from vertex components
that are natural on generating edge classes `homMk u`, with no `[K.Quasicategory]` hypothesis. -/
private def homotopyCategoryNatIso {F G : HomotopyCategory K ⥤ D}
    (iso : ∀ y : K _⦋0⦌, F.obj (HomotopyCategory.mk y) ≅ G.obj (HomotopyCategory.mk y))
    (hmap : ∀ {y₁ y₂ : K _⦋0⦌} (u : Edge y₁ y₂),
      F.map (homMk u) ≫ (iso y₂).hom = (iso y₁).hom ≫ G.map (homMk u)) :
    F ≅ G :=
  Truncated.HomotopyCategory.mkNatIso (V := (truncation 2).obj K) (F := F) (G := G) iso
    (fun {_ _} e ↦ hmap (Edge.ofTruncated e))

private theorem homotopyCategoryNatIso_app_mk {F G : HomotopyCategory K ⥤ D}
    (iso : ∀ y : K _⦋0⦌, F.obj (HomotopyCategory.mk y) ≅ G.obj (HomotopyCategory.mk y))
    (hmap : ∀ {y₁ y₂ : K _⦋0⦌} (u : Edge y₁ y₂),
      F.map (homMk u) ≫ (iso y₂).hom = (iso y₁).hom ≫ G.map (homMk u))
    (y : K _⦋0⦌) :
    (homotopyCategoryNatIso iso hmap).app (HomotopyCategory.mk y) = iso y :=
  Iso.ext rfl

end

section
variable {C E M N : Type*} [Category* C] [Category* E] [Category* M] [Category* N]

/-- Conjugation rule aligning `(Ψ.map φ)` under object charts `(iso₁, iso₂)` with `(Φ.map φ)`
under object casts `(ho₁, ho₂)`, whenever `α : Ψ ≅ Φ` has components `iso_k ≪≫ eqToIso ho_k.symm`. -/
private theorem chartReader_conj
    {Ψ Φ : C ⥤ M} (α : Ψ ≅ Φ)
    {y₁ y₂ : C} (φ : y₁ ⟶ y₂)
    {d₁ d₂ : M} (iso₁ : Ψ.obj y₁ ≅ d₁) (iso₂ : Ψ.obj y₂ ≅ d₂)
    (ho₁ : Φ.obj y₁ = d₁) (ho₂ : Φ.obj y₂ = d₂)
    (hα₁ : α.hom.app y₁ = iso₁.hom ≫ eqToHom ho₁.symm)
    (hα₂ : α.hom.app y₂ = iso₂.hom ≫ eqToHom ho₂.symm) :
    iso₁.inv ≫ Ψ.map φ ≫ iso₂.hom =
      eqToHom ho₁.symm ≫ Φ.map φ ≫ eqToHom ho₂ := by
  subst d₁ d₂
  have hnat := α.hom.naturality φ
  rw [hα₁, hα₂, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id] at hnat
  rw [hnat, Iso.inv_hom_id_assoc, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Transfer `ArrowChartAgreement` from `(Ψ, iso₁, iso₂)` to `(Φ, eqToIso ho₁, eqToIso ho₂)`. -/
private theorem ArrowChartAgreement.of_chartReader
    {Ψ Φ : C ⥤ M} (α : Ψ ≅ Φ)
    {F : E ⥤ M} {y₁ y₂ : C} {φ : y₁ ⟶ y₂}
    {d₁ d₂ : M} {iso₁ : Ψ.obj y₁ ≅ d₁} {iso₂ : Ψ.obj y₂ ≅ d₂}
    {z₁ z₂ : E} {ω : z₁ ⟶ z₂}
    (h : ArrowChartAgreement Ψ F φ iso₁ iso₂ ω)
    (ho₁ : Φ.obj y₁ = d₁) (ho₂ : Φ.obj y₂ = d₂)
    (hα₁ : α.hom.app y₁ = iso₁.hom ≫ eqToHom ho₁.symm)
    (hα₂ : α.hom.app y₂ = iso₂.hom ≫ eqToHom ho₂.symm) :
    ArrowChartAgreement Φ F φ (eqToIso ho₁) (eqToIso ho₂) ω := by
  obtain ⟨h₁, h₂, θ₁, θ₂, hθ₁, hθ₂, _, hinv⟩ := h
  let θ₁' := eqToIso ho₁ ≪≫ eqToIso h₁
  let θ₂' := eqToIso ho₂ ≪≫ eqToIso h₂
  have hconj := chartReader_conj α φ iso₁ iso₂ ho₁ ho₂ hα₁ hα₂
  have hinv' : F.map ω = θ₁'.inv ≫ Φ.map φ ≫ θ₂'.hom := by
    calc F.map ω
      _ = θ₁.inv ≫ Ψ.map φ ≫ θ₂.hom := hinv
      _ = (eqToHom h₁.symm ≫ iso₁.inv) ≫ Ψ.map φ ≫ (iso₂.hom ≫ eqToHom h₂) := by
          rw [hθ₁, hθ₂]; rfl
      _ = eqToHom h₁.symm ≫ (iso₁.inv ≫ Ψ.map φ ≫ iso₂.hom) ≫ eqToHom h₂ := by
          simp only [Category.assoc]
      _ = eqToHom h₁.symm ≫ (eqToHom ho₁.symm ≫ Φ.map φ ≫ eqToHom ho₂) ≫ eqToHom h₂ := by
          rw [hconj]
      _ = θ₁'.inv ≫ Φ.map φ ≫ θ₂'.hom := by
          dsimp only [θ₁', θ₂', Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom]
          simp only [Category.assoc]
  have hcomm' : Φ.map φ ≫ θ₂'.hom = θ₁'.hom ≫ F.map ω := by
    rw [hinv', ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  exact ⟨h₁, h₂, θ₁', θ₂', rfl, rfl, hcomm', hinv'⟩

/-- Extract pure `eqToHom` alignment between `Φ.map φ` and `F.map ω` (and after composing with
any functor `G : M ⥤ N`) from `ArrowChartAgreement` on `(Φ, eqToIso ho₁, eqToIso ho₂)`. -/
private theorem ArrowChartAgreement.eqToHom_alignment
    {Φ : C ⥤ M} {F : E ⥤ M}
    {y₁ y₂ : C} {φ : y₁ ⟶ y₂}
    {d₁ d₂ : M} {ho₁ : Φ.obj y₁ = d₁} {ho₂ : Φ.obj y₂ = d₂}
    {z₁ z₂ : E} {ω : z₁ ⟶ z₂}
    (h : ArrowChartAgreement Φ F φ (eqToIso ho₁) (eqToIso ho₂) ω) :
    ∃ (e₁ : Φ.obj y₁ = F.obj z₁) (e₂ : Φ.obj y₂ = F.obj z₂),
      Φ.map φ = eqToHom e₁ ≫ F.map ω ≫ eqToHom e₂.symm ∧
      F.map ω = eqToHom e₁.symm ≫ Φ.map φ ≫ eqToHom e₂ ∧
      ∀ (G : M ⥤ N),
        (Φ ⋙ G).map φ =
          eqToHom (congrArg G.obj e₁) ≫ (F ⋙ G).map ω ≫
            eqToHom (congrArg G.obj e₂).symm ∧
        (F ⋙ G).map ω =
          eqToHom (congrArg G.obj e₁).symm ≫ (Φ ⋙ G).map φ ≫
            eqToHom (congrArg G.obj e₂) := by
  obtain ⟨h₁, h₂, θ₁, θ₂, hθ₁, hθ₂, _, hinv⟩ := h
  let e₁ : Φ.obj y₁ = F.obj z₁ := ho₁.trans h₁
  let e₂ : Φ.obj y₂ = F.obj z₂ := ho₂.trans h₂
  have hF : F.map ω = eqToHom e₁.symm ≫ Φ.map φ ≫ eqToHom e₂ := by
    rw [hinv, hθ₁, hθ₂]
    dsimp only [Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom]
    rw [eqToHom_trans, eqToHom_trans]
  have hΦ : Φ.map φ = eqToHom e₁ ≫ F.map ω ≫ eqToHom e₂.symm := by
    rw [hF]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  refine ⟨e₁, e₂, hΦ, hF, fun G ↦ ⟨?_, ?_⟩⟩
  · change G.map (Φ.map φ) = _
    rw [hΦ, G.map_comp, G.map_comp, eqToHom_map, eqToHom_map]
    rfl
  · change G.map (F.map ω) = _
    rw [hF, G.map_comp, G.map_comp, eqToHom_map, eqToHom_map]
    rfl

/-- Substitute the reader in the upper side of `CornerFaces`. The postcomposition
`G` can be universe descent. The two following maps, the diagonal, its endpoint
equalities and the upper triangle leg are unchanged. -/
private theorem ArrowChartAgreement.upperFaceCoordinates_iff
    {Φ : C ⥤ M} {F : E ⥤ M}
    {y₁ y₂ : C} {φ : y₁ ⟶ y₂}
    {d₁ d₂ : M} {ho₁ : Φ.obj y₁ = d₁} {ho₂ : Φ.obj y₂ = d₂}
    {z₁ z₂ : E} {ω : z₁ ⟶ z₂}
    (h : ArrowChartAgreement Φ F φ (eqToIso ho₁) (eqToIso ho₂) ω)
    {K : SSet.{v}} {T : SSet.{u}} (G : M ⥤ HomotopyCategory T)
    (H : HomotopyCategory K ⥤ HomotopyCategory T) {s t : K _⦋0⦌} (δ : Edge s t)
    {a b c : HomotopyCategory T} (hs : (Φ ⋙ G).obj y₁ = H.obj (.mk s))
    (ht : H.obj (.mk t) = b) (right : (Φ ⋙ G).obj y₂ ⟶ a)
    (across : a ⟶ c) (leg : b ⟶ c) :
    ∃ (e₁ : Φ.obj y₁ = F.obj z₁) (e₂ : Φ.obj y₂ = F.obj z₂),
      FaceCoordinates H δ hs ht (((Φ ⋙ G).map φ ≫ right) ≫ across) leg ↔
        FaceCoordinates H δ hs ht
          (((eqToHom (congrArg G.obj e₁) ≫ (F ⋙ G).map ω ≫
            eqToHom (congrArg G.obj e₂).symm) ≫ right) ≫ across) leg := by
  obtain ⟨e₁, e₂, _, _, hmap⟩ := h.eqToHom_alignment (N := HomotopyCategory T)
  refine ⟨e₁, e₂, ?_⟩
  rw [(hmap G).1]

end

/-! ### Natural isomorphism `fiberCornerFunctor χ hf a pb ≅ Φ` and conjugation -/

section
variable {S Z : SSet.{v + 1}} (χ : S ⟶ ambientOppositeCatInfinity.{v})
  {q : Z ⟶ S} {f : Z ⟶ pullback ambientUniversalProjection.{v}.hom χ}
  (hf : f ≫ pullback.snd _ χ = q)
  (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{v})
  (hm : m.left = f ≫ pullback.fst _ χ)
  (a : S _⦋0⦌) {A : SSet.{v + 1}} {j : A ⟶ Z} {t : A ⟶ Δ[0]}
  (pb : IsPullback j t q (SSet.const a))

/-- Packaged vertex and edge reader equations for a functor
`Φ : HomotopyCategory A ⥤ HomotopyCategory (modelAt χ a)` on a pullback fiber `A` over `a`. -/
private def ReadsFiberCorner
    (Φ : HomotopyCategory A ⥤ HomotopyCategory (modelAt χ a)) : Prop :=
  (∀ y : A _⦋0⦌,
    Φ.obj (HomotopyCategory.mk y) =
      HomotopyCategory.mk (SSet.yonedaEquiv
        (readModelPoint χ a m (SSet.const y ≫ j)
          (fiberVertexBase χ a pb (SSet.const y))))) ∧
  ∀ {y₁ y₂ : A _⦋0⦌} (u : Edge y₁ y₂),
    ∃ (h₁ : Φ.obj (.mk y₁) =
        .mk (SSet.yonedaEquiv (readModelPoint χ a m (SSet.const y₁ ≫ j)
          (fiberVertexBase χ a pb (SSet.const y₁)))))
      (h₂ : Φ.obj (.mk y₂) =
        .mk (SSet.yonedaEquiv (readModelPoint χ a m (SSet.const y₂ ≫ j)
          (fiberVertexBase χ a pb (SSet.const y₂))))),
      Φ.map (homMk u) =
        eqToHom h₁ ≫ homMk (fiberReadTypedEdge χ m a pb u) ≫ eqToHom h₂.symm

private theorem ReadsFiberCorner.map_eq
    {Φ : HomotopyCategory A ⥤ HomotopyCategory (modelAt χ a)}
    (hΦ : ReadsFiberCorner χ m a pb Φ) {y₁ y₂ : A _⦋0⦌} (u : Edge y₁ y₂) :
    Φ.map (homMk u) =
      eqToHom (hΦ.1 y₁) ≫ homMk (fiberReadTypedEdge χ m a pb u) ≫
        eqToHom (hΦ.1 y₂).symm := by
  obtain ⟨h₁, h₂, hu⟩ := hΦ.2 u
  exact hu

/-- Build `ReadsFiberCorner` from any vertex and edge simplex presentation on `(Z, q ≫ χ)`
whose underlying projection agrees with `m.left`. -/
private theorem readsFiberCorner_of_simplex
    (Φ : HomotopyCategory A ⥤ HomotopyCategory (modelAt χ a))
    {p' : Z ⟶ ambientOppositeCatInfinity.{v}}
    (r' : Over.mk p' ⟶ ambientUniversalProjection.{v})
    (hr' : r'.left = m.left)
    (hobj : ∀ y : A _⦋0⦌,
      ∃ (v_y : Δ[0] ⟶ Z) (hv_over : v_y ≫ p' = universalPoint χ a),
        v_y = SSet.const y ≫ j ∧
        Φ.obj (.mk y) = .mk (SSet.yonedaEquiv (readModelPoint χ a r' v_y hv_over)))
    (hmap : ∀ {y₁ y₂ : A _⦋0⦌} (u : Edge y₁ y₂),
      ∃ (a₁ a₂ : (modelAt χ a) _⦋0⦌) (e' : Edge a₁ a₂)
        (f_Z : Δ[1] ⟶ Z) (hf_over : f_Z ≫ p' = stdSimplex.σ 0 ≫ universalPoint χ a)
        (h₁ : Φ.obj (.mk y₁) = .mk a₁) (h₂ : Φ.obj (.mk y₂) = .mk a₂),
        f_Z = SSet.yonedaEquiv.symm u.edge ≫ j ∧
        SSet.yonedaEquiv.symm e'.edge =
          readEdge (universalPoint χ a) r' f_Z hf_over ∧
        Φ.map (homMk u) = eqToHom h₁ ≫ homMk e' ≫ eqToHom h₂.symm) :
    ReadsFiberCorner χ m a pb Φ := by
  have hΦ_obj : ∀ y : A _⦋0⦌,
      Φ.obj (HomotopyCategory.mk y) =
        HomotopyCategory.mk (SSet.yonedaEquiv
          (readModelPoint χ a m (SSet.const y ≫ j)
            (fiberVertexBase χ a pb (SSet.const y)))) := by
    intro y
    obtain ⟨v_y, hv_over, hv_eq, hy⟩ := hobj y
    rw [hy]
    apply congrArg (HomotopyCategory.mk ∘ SSet.yonedaEquiv)
    unfold readModelPoint
    exact readPoint_eq (universalPoint χ a) r' m v_y (SSet.const y ≫ j) hv_over
      (fiberVertexBase χ a pb (SSet.const y))
      ((congrArg (v_y ≫ ·) hr').trans (congrArg (· ≫ m.left) hv_eq))
  refine ⟨hΦ_obj, fun {y₁ y₂} u ↦ ?_⟩
  obtain ⟨a₁, a₂, e', f_Z, hf_over, h₁, h₂, hf_eq, he', humap⟩ := hmap u
  have hsimp : SSet.yonedaEquiv.symm e'.edge =
      SSet.yonedaEquiv.symm (fiberReadTypedEdge χ m a pb u).edge := by
    rw [he', fiberReadTypedEdge_eq]
    exact readEdge_eq (universalPoint χ a) r' m f_Z (SSet.yonedaEquiv.symm u.edge ≫ j)
      hf_over (fiberEdgeBase χ a pb (SSet.yonedaEquiv.symm u.edge))
      ((congrArg (f_Z ≫ ·) hr').trans (congrArg (· ≫ m.left) hf_eq))
  obtain ⟨ha, hb, hmk⟩ := homMk_eq_of_simplex_eq e' (fiberReadTypedEdge χ m a pb u) hsimp
  refine ⟨h₁.trans (congrArg HomotopyCategory.mk ha),
    h₂.trans (congrArg HomotopyCategory.mk hb), ?_⟩
  rw [humap, hmk]
  exact eqToHom_comp_mid _ _ _ _ _

section
variable
    (D : HomotopyCategory (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) ⥤
      HomotopyCategory (modelAt χ a))
    (hD : ReadsUniversalFiberEdges χ a D)
    (Φ : HomotopyCategory A ⥤ HomotopyCategory (modelAt χ a))
    (hΦ_obj : ∀ y : A _⦋0⦌,
      Φ.obj (HomotopyCategory.mk y) =
        HomotopyCategory.mk (SSet.yonedaEquiv
          (readModelPoint χ a m (SSet.const y ≫ j)
            (fiberVertexBase χ a pb (SSet.const y)))))
    (hΦ_map : ∀ {y₁ y₂ : A _⦋0⦌} (u : Edge y₁ y₂),
      Φ.map (homMk u) =
        eqToHom (hΦ_obj y₁) ≫ homMk (fiberReadTypedEdge χ m a pb u) ≫
          eqToHom (hΦ_obj y₂).symm)

/-- Use precisely the vertex charts of the classifier, followed by the reader casts. -/
private def fiberCornerReaderIso :
    fiberCornerFunctor χ hf a pb ≅ Φ :=
  homotopyCategoryNatIso (K := A) (F := fiberCornerFunctor χ hf a pb) (G := Φ)
    (fun y ↦ fiberCornerObjIso χ hf m hm a pb D hD.1 y ≪≫ eqToIso (hΦ_obj y).symm)
    (fun {y₁ y₂} u ↦ by
      dsimp only [Iso.trans_hom, eqToIso.hom]
      rw [← Category.assoc, fiberCornerFunctor_map_homMk χ hf m hm a pb D hD u, hΦ_map u]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])

private theorem fiberCornerReaderIso_app_mk
    (y : A _⦋0⦌) :
    (fiberCornerReaderIso χ hf m hm a pb D hD Φ hΦ_obj hΦ_map).app (HomotopyCategory.mk y) =
      fiberCornerObjIso χ hf m hm a pb D hD.1 y ≪≫ eqToIso (hΦ_obj y).symm :=
  Iso.ext rfl

private theorem fiberCornerReaderIso_hom_app_mk
    (y : A _⦋0⦌) :
    (fiberCornerReaderIso χ hf m hm a pb D hD Φ hΦ_obj hΦ_map).hom.app (HomotopyCategory.mk y) =
      (fiberCornerObjIso χ hf m hm a pb D hD.1 y).hom ≫ eqToHom (hΦ_obj y).symm :=
  rfl

private theorem fiberCornerReaderIso_inv_app_mk
    (y : A _⦋0⦌) :
    (fiberCornerReaderIso χ hf m hm a pb D hD Φ hΦ_obj hΦ_map).inv.app (HomotopyCategory.mk y) =
      eqToHom (hΦ_obj y) ≫ (fiberCornerObjIso χ hf m hm a pb D hD.1 y).inv :=
  rfl

include hΦ_map in
/-- Conjugation rule on `fiberCornerFunctor`: conjugating `(fiberCornerFunctor χ hf a pb).map φ`
by `fiberCornerObjIso` produces `Φ.map φ` with the object casts `eqToHom (hΦ_obj _)`. -/
private theorem fiberCornerReader_conj
    {y₁ y₂ : A _⦋0⦌} (φ : HomotopyCategory.mk y₁ ⟶ HomotopyCategory.mk y₂) :
    (fiberCornerObjIso χ hf m hm a pb D hD.1 y₁).inv ≫
        (fiberCornerFunctor χ hf a pb).map φ ≫
        (fiberCornerObjIso χ hf m hm a pb D hD.1 y₂).hom =
      eqToHom (hΦ_obj y₁).symm ≫ Φ.map φ ≫ eqToHom (hΦ_obj y₂) :=
  chartReader_conj (fiberCornerReaderIso χ hf m hm a pb D hD Φ hΦ_obj hΦ_map) φ
    (fiberCornerObjIso χ hf m hm a pb D hD.1 y₁)
    (fiberCornerObjIso χ hf m hm a pb D hD.1 y₂)
    (hΦ_obj y₁) (hΦ_obj y₂) rfl rfl

include hΦ_map in
/-- Transfer `ArrowChartAgreement` on `fiberCornerFunctor` directly to the reader `Φ`
with `eqToIso (hΦ_obj _)` endpoint charts. -/
private theorem fiberCornerReader_arrowChartAgreement
    {E : Type*} [Category* E] (F : E ⥤ HomotopyCategory (modelAt χ a))
    {y₁ y₂ : A _⦋0⦌} {φ : HomotopyCategory.mk y₁ ⟶ HomotopyCategory.mk y₂}
    {z₁ z₂ : E} {ω : z₁ ⟶ z₂}
    (h : ArrowChartAgreement (fiberCornerFunctor χ hf a pb) F φ
      (fiberCornerObjIso χ hf m hm a pb D hD.1 y₁)
      (fiberCornerObjIso χ hf m hm a pb D hD.1 y₂) ω) :
    ArrowChartAgreement Φ F φ (eqToIso (hΦ_obj y₁)) (eqToIso (hΦ_obj y₂)) ω :=
  h.of_chartReader (fiberCornerReaderIso χ hf m hm a pb D hD Φ hΦ_obj hΦ_map)
    (hΦ_obj y₁) (hΦ_obj y₂) rfl rfl

end

include hm in
/-- Bundled `ReadsFiberCorner` wrapper for `fiberCornerReaderIso`. -/
private def fiberCornerReaderIso_of_reads
    (D : HomotopyCategory (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) ⥤
      HomotopyCategory (modelAt χ a))
    (hD : ReadsUniversalFiberEdges χ a D)
    (Φ : HomotopyCategory A ⥤ HomotopyCategory (modelAt χ a))
    (hΦ : ReadsFiberCorner χ m a pb Φ) :
    fiberCornerFunctor χ hf a pb ≅ Φ :=
  fiberCornerReaderIso χ hf m hm a pb D hD Φ hΦ.1 hΦ.map_eq

include hf hm in
private theorem isEquivalence_of_readsFiberCorner
    (hq : IsCartesianFibration q) (he : SimplicialMap.IsCategoricalEquivalence f)
    (D : HomotopyCategory (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) ⥤
      HomotopyCategory (modelAt χ a))
    (hD : ReadsUniversalFiberEdges χ a D)
    (Φ : HomotopyCategory A ⥤ HomotopyCategory (modelAt χ a))
    (hΦ : ReadsFiberCorner χ m a pb Φ) :
    Φ.IsEquivalence := by
  let _ := isEquivalence_fiberCornerFunctor χ hq hf he a pb
  exact Functor.isEquivalence_of_iso (fiberCornerReaderIso_of_reads χ hf m hm a pb D hD Φ hΦ)

end

/-! ### Specialization to `rowCornerFunctor`, `rowCornerObjIso`, and upper-face `w.app (.mk y)` -/

section
variable {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
  (χ : Base.{u + 2} ⟶ ambientOppositeCatInfinity.{u + 1})
  {f : Z ⟶ pullback ambientUniversalProjection.{u + 1}.hom χ}
  (hf : f ≫ pullback.snd _ χ = q)
  (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{u + 1})
  (hm : m.left = f ≫ pullback.fst _ χ)

/-- Packaged vertex and edge reader equations for a corner reader `Φ` on
`correspondenceFiber g i` at row `k`, vertex `i` of Lurie's terminal shift square. -/
private abbrev ReadsRowCorner (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1])
    (w : g = pullback.snd q (row e k)) (i : Fin 2)
    (Φ : HomotopyCategory (correspondenceFiber g i) ⥤
      HomotopyCategory (modelAt χ (node e k i))) : Prop :=
  ReadsFiberCorner χ m (node e k i) (rowPoint q e k g w i) Φ

section
variable (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1])
    (w : g = pullback.snd q (row e k)) (i : Fin 2)
    (D : HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint χ (node e k i))) ⥤ HomotopyCategory (modelAt χ (node e k i)))
    (hD : ReadsUniversalFiberEdges χ (node e k i) D)
    (Φ : HomotopyCategory (correspondenceFiber g i) ⥤
      HomotopyCategory (modelAt χ (node e k i)))
    (hΦ_obj : ∀ y : (correspondenceFiber g i) _⦋0⦌,
      Φ.obj (HomotopyCategory.mk y) =
        HomotopyCategory.mk (SSet.yonedaEquiv
          (readModelPoint χ (node e k i) m (SSet.const y ≫ intoTotal q e k g i)
            (fiberVertexBase χ (node e k i) (rowPoint q e k g w i) (SSet.const y)))))
    (hΦ_map : ∀ {y₁ y₂ : (correspondenceFiber g i) _⦋0⦌} (u : Edge y₁ y₂),
      Φ.map (homMk u) =
        eqToHom (hΦ_obj y₁) ≫
          homMk (fiberReadTypedEdge χ m (node e k i) (rowPoint q e k g w i) u) ≫
          eqToHom (hΦ_obj y₂).symm)

/-- Coherent natural isomorphism `rowCornerFunctor q e χ hf k g w i ≅ Φ` at each corner
`(k, g, w, i)` of Lurie's terminal shift square. -/
private def rowCornerReaderIso :
    rowCornerFunctor q e χ hf k g w i ≅ Φ :=
  fiberCornerReaderIso χ hf m hm (node e k i) (rowPoint q e k g w i) D hD Φ hΦ_obj hΦ_map

private theorem rowCornerReaderIso_app_mk
    (y : (correspondenceFiber g i) _⦋0⦌) :
    (rowCornerReaderIso q e χ hf m hm k g w i D hD Φ hΦ_obj hΦ_map).app
        (HomotopyCategory.mk y) =
      rowCornerObjIso q e χ hf m hm k g w i D hD.1 y ≪≫ eqToIso (hΦ_obj y).symm :=
  fiberCornerReaderIso_app_mk χ hf m hm (node e k i) (rowPoint q e k g w i)
    D hD Φ hΦ_obj hΦ_map y

private theorem rowCornerReaderIso_hom_app_mk
    (y : (correspondenceFiber g i) _⦋0⦌) :
    (rowCornerReaderIso q e χ hf m hm k g w i D hD Φ hΦ_obj hΦ_map).hom.app
        (HomotopyCategory.mk y) =
      (rowCornerObjIso q e χ hf m hm k g w i D hD.1 y).hom ≫ eqToHom (hΦ_obj y).symm :=
  rfl

private theorem rowCornerReaderIso_inv_app_mk
    (y : (correspondenceFiber g i) _⦋0⦌) :
    (rowCornerReaderIso q e χ hf m hm k g w i D hD Φ hΦ_obj hΦ_map).inv.app
        (HomotopyCategory.mk y) =
      eqToHom (hΦ_obj y) ≫ (rowCornerObjIso q e χ hf m hm k g w i D hD.1 y).inv :=
  rfl

include hΦ_map in
/-- Conjugation rule at corner `(k, g, w, i)` aligning `(rowCornerFunctor ...).map φ` on
`rowCornerObjIso` with `Φ.map φ` and the induced `eqToHom` casts. -/
private theorem rowCornerReader_conj
    {y₁ y₂ : (correspondenceFiber g i) _⦋0⦌}
    (φ : HomotopyCategory.mk y₁ ⟶ HomotopyCategory.mk y₂) :
    (rowCornerObjIso q e χ hf m hm k g w i D hD.1 y₁).inv ≫
        (rowCornerFunctor q e χ hf k g w i).map φ ≫
        (rowCornerObjIso q e χ hf m hm k g w i D hD.1 y₂).hom =
      eqToHom (hΦ_obj y₁).symm ≫ Φ.map φ ≫ eqToHom (hΦ_obj y₂) :=
  fiberCornerReader_conj χ hf m hm (node e k i) (rowPoint q e k g w i)
    D hD Φ hΦ_obj hΦ_map φ

end

include hm in
private def rowCornerReaderIso_of_reads (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1])
    (w : g = pullback.snd q (row e k)) (i : Fin 2)
    (D : HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint χ (node e k i))) ⥤ HomotopyCategory (modelAt χ (node e k i)))
    (hD : ReadsUniversalFiberEdges χ (node e k i) D)
    (Φ : HomotopyCategory (correspondenceFiber g i) ⥤
      HomotopyCategory (modelAt χ (node e k i)))
    (hΦ : ReadsRowCorner q e χ m k g w i Φ) :
    rowCornerFunctor q e χ hf k g w i ≅ Φ :=
  rowCornerReaderIso q e χ hf m hm k g w i D hD Φ hΦ.1 hΦ.map_eq

include hf hm in
/-- Deduce `Φ.IsEquivalence` at corner `(k, g, w, i)` directly from
`CellCorners.isEquivalence_rowCornerFunctor` under `(hq, he)` via `rowCornerReaderIso`. -/
private theorem isEquivalence_of_rowCornerReader
    (hq : IsCartesianFibration q) (he : SimplicialMap.IsCategoricalEquivalence f)
    (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1])
    (w : g = pullback.snd q (row e k)) (i : Fin 2)
    (D : HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint χ (node e k i))) ⥤ HomotopyCategory (modelAt χ (node e k i)))
    (hD : ReadsUniversalFiberEdges χ (node e k i) D)
    (Φ : HomotopyCategory (correspondenceFiber g i) ⥤
      HomotopyCategory (modelAt χ (node e k i)))
    (hΦ_obj : ∀ y : (correspondenceFiber g i) _⦋0⦌,
      Φ.obj (HomotopyCategory.mk y) =
        HomotopyCategory.mk (SSet.yonedaEquiv
          (readModelPoint χ (node e k i) m (SSet.const y ≫ intoTotal q e k g i)
            (fiberVertexBase χ (node e k i) (rowPoint q e k g w i) (SSet.const y)))))
    (hΦ_map : ∀ {y₁ y₂ : (correspondenceFiber g i) _⦋0⦌} (u : Edge y₁ y₂),
      Φ.map (homMk u) =
        eqToHom (hΦ_obj y₁) ≫
          homMk (fiberReadTypedEdge χ m (node e k i) (rowPoint q e k g w i) u) ≫
          eqToHom (hΦ_obj y₂).symm) :
    Φ.IsEquivalence := by
  let _ := isEquivalence_rowCornerFunctor q e χ hq hf he k g w i
  exact Functor.isEquivalence_of_iso
    (rowCornerReaderIso q e χ hf m hm k g w i D hD Φ hΦ_obj hΦ_map)

include hf hm in
private theorem isEquivalence_of_readsRowCorner
    (hq : IsCartesianFibration q) (he : SimplicialMap.IsCategoricalEquivalence f)
    (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1])
    (w : g = pullback.snd q (row e k)) (i : Fin 2)
    (D : HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint χ (node e k i))) ⥤ HomotopyCategory (modelAt χ (node e k i)))
    (hD : ReadsUniversalFiberEdges χ (node e k i) D)
    (Φ : HomotopyCategory (correspondenceFiber g i) ⥤
      HomotopyCategory (modelAt χ (node e k i)))
    (hΦ : ReadsRowCorner q e χ m k g w i Φ) :
    Φ.IsEquivalence :=
  isEquivalence_of_rowCornerReader q e χ hf m hm hq he k g w i D hD Φ hΦ.1 hΦ.map_eq

include hm in
set_option maxHeartbeats 400000 in
/-- Conjugation rule aligning `w_nat.app (HomotopyCategory.mk y)` on the `(0, 0)` corner chart
`rowCornerObjIso` with `Φ.map (w_nat.app (HomotopyCategory.mk y))`, for any comparison
transformation `w_nat : mapHomotopyCategory b₁ ⋙ mapHomotopyCategory R' ⟶
mapHomotopyCategory R ⋙ mapHomotopyCategory b₀` (in particular `transportCell`). -/
private theorem rowCornerReader_app_conj
    (P : top q e ⟶ pullback q (row e 1))
    (r : pullback q (row e 1) ⟶ Δ[1])
    (hw : P ≫ r = pullback.snd q (row e 0))
    (D : HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint χ (node e 0 0))) ⥤ HomotopyCategory (modelAt χ (node e 0 0)))
    (hD : ReadsUniversalFiberEdges χ (node e 0 0) D)
    (Φ : HomotopyCategory (correspondenceFiber (P ≫ r) 0) ⥤
      HomotopyCategory (modelAt χ (node e 0 0)))
    (hΦ_obj : ∀ y : (correspondenceFiber (P ≫ r) 0) _⦋0⦌,
      Φ.obj (HomotopyCategory.mk y) =
        HomotopyCategory.mk (SSet.yonedaEquiv
          (readModelPoint χ (node e 0 0) m (SSet.const y ≫ intoTotal q e 0 (P ≫ r) 0)
            (fiberVertexBase χ (node e 0 0) (rowPoint q e 0 (P ≫ r) hw 0) (SSet.const y)))))
    (hΦ_map : ∀ {y₁ y₂ : (correspondenceFiber (P ≫ r) 0) _⦋0⦌} (u : Edge y₁ y₂),
      Φ.map (homMk u) =
        eqToHom (hΦ_obj y₁) ≫
          homMk (fiberReadTypedEdge χ m (node e 0 0) (rowPoint q e 0 (P ≫ r) hw 0) u) ≫
          eqToHom (hΦ_obj y₂).symm)
    {R : correspondenceFiber r 1 ⟶ correspondenceFiber r 0}
    {R' : correspondenceFiber (P ≫ r) 1 ⟶ correspondenceFiber (P ≫ r) 0}
    {b₀ : VerticalRight P r 0} {b₁ : VerticalRight P r 1}
    (w_nat : mapHomotopyCategory b₁ ⋙ mapHomotopyCategory R' ⟶
      mapHomotopyCategory R ⋙ mapHomotopyCategory b₀)
    (y : (correspondenceFiber r 1) _⦋0⦌) :
    let y₁ := R'.app (op ⦋0⦌) (b₁.app (op ⦋0⦌) y)
    let y₂ := b₀.app (op ⦋0⦌) (R.app (op ⦋0⦌) y)
    (rowCornerObjIso q e χ hf m hm 0 (P ≫ r) hw 0 D hD.1 y₁).inv ≫
        (rowCornerFunctor q e χ hf 0 (P ≫ r) hw 0).map (w_nat.app (HomotopyCategory.mk y)) ≫
        (rowCornerObjIso q e χ hf m hm 0 (P ≫ r) hw 0 D hD.1 y₂).hom =
      eqToHom (hΦ_obj y₁).symm ≫ Φ.map (w_nat.app (HomotopyCategory.mk y)) ≫
        eqToHom (hΦ_obj y₂) :=
  rowCornerReader_conj q e χ hf m hm 0 (P ≫ r) hw 0 D hD Φ hΦ_obj hΦ_map
    (w_nat.app (HomotopyCategory.mk y))

include hm in
/-- Upper-face arrow agreement for the reader `Φ` at corner `(0, 0)`, replacing
`(rowCornerFunctor, rowCornerObjIso)` in `CornerEdge.UpperFaceCornerAgreement` with
`(Φ, eqToIso (hΦ_obj _))`. -/
private theorem readerUpperFaceAgreement
    {m' : Over.mk (q ≫ χ) ⟶ (coherentUnstraighteningFunctor ShiftSection.ambientLabel).obj
      ambientMarkedEvaluation.{u + 1}.diagram}
    (g₀ : pullback q (row e 0) ⟶ Δ[1]) (hw : g₀ = pullback.snd q (row e 0))
    (D : HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint χ (node e 0 0))) ⥤ HomotopyCategory (modelAt χ (node e 0 0)))
    (hD : ReadsUniversalFiberEdges χ (node e 0 0) D)
    (Φ : HomotopyCategory (correspondenceFiber g₀ 0) ⥤
      HomotopyCategory (modelAt χ (node e 0 0)))
    (hΦ_obj : ∀ y : (correspondenceFiber g₀ 0) _⦋0⦌,
      Φ.obj (HomotopyCategory.mk y) =
        HomotopyCategory.mk (SSet.yonedaEquiv
          (readModelPoint χ (node e 0 0) m (SSet.const y ≫ intoTotal q e 0 g₀ 0)
            (fiberVertexBase χ (node e 0 0) (rowPoint q e 0 g₀ hw 0) (SSet.const y)))))
    (hΦ_map : ∀ {y₁ y₂ : (correspondenceFiber g₀ 0) _⦋0⦌} (u : Edge y₁ y₂),
      Φ.map (homMk u) =
        eqToHom (hΦ_obj y₁) ≫
          homMk (fiberReadTypedEdge χ m (node e 0 0) (rowPoint q e 0 g₀ hw 0) u) ≫
          eqToHom (hΦ_obj y₂).symm)
    {y₁ y₂ : (correspondenceFiber g₀ 0) _⦋0⦌}
    (w_y : HomotopyCategory.mk y₁ ⟶ HomotopyCategory.mk y₂)
    {f_col : Δ[1] ⟶ Z}
    {s_col : Δ[0] ⟶ ambientOppositeCatInfinity.{u + 1}}
    (hs_col : s_col = universalPoint χ (node e 0 0))
    (hf_col : f_col ≫ (q ≫ χ) = stdSimplex.σ 0 ≫ s_col)
    (hagr : UpperFaceCornerAgreement q e χ hf m hm m' g₀ hw D hD.1
      w_y f_col s_col hs_col hf_col) :
    ArrowChartAgreement Φ (transposedValueChart χ (node e 0 0) hs_col) w_y
      (eqToIso (hΦ_obj y₁)) (eqToIso (hΦ_obj y₂))
      (homMk (transposedFiberEdge (q ≫ χ) ShiftSection.ambientLabel
        ambientMarkedEvaluation.diagram m' f_col s_col hf_col)) :=
  fiberCornerReader_arrowChartAgreement χ hf m hm (node e 0 0) (rowPoint q e 0 g₀ hw 0)
    D hD Φ hΦ_obj hΦ_map (transposedValueChart χ (node e 0 0) hs_col) hagr

section
variable
    (P : top q e ⟶ pullback q (row e 1))
    (r : pullback q (row e 1) ⟶ Δ[1])
    (hw : P ≫ r = pullback.snd q (row e 0))
    (hfr : IsCartesianFibration r) (hfr' : IsCartesianFibration (P ≫ r))
    {R : correspondenceFiber r 1 ⟶ correspondenceFiber r 0}
    {R' : correspondenceFiber (P ≫ r) 1 ⟶ correspondenceFiber (P ≫ r) 0}
    (hr : (strictIntervalCorrespondence r).IsAssociatedRight R)
    (hr' : (strictIntervalCorrespondence (P ≫ r)).IsAssociatedRight R')
    (adj : ∀ i, Σ G : VerticalRight P r i,
      mapHomotopyCategory (correspondenceFiberMap P r i) ⊣ mapHomotopyCategory G)

/-- Parametric componentwise upper-face witness for the reader `Φ` on a lifted square `L`,
keeping `(P, r, R, R', adj)` parametric so `verticalAdjunction` and `rightTransport` are
never unfolded during statement elaboration. -/
private def LiftedReaderUpperFaceComponent
    (Φ : HomotopyCategory (correspondenceFiber (P ≫ r) 0) ⥤
      HomotopyCategory (modelAt χ (node e 0 0)))
    (hΦ_obj : ∀ y : (correspondenceFiber (P ≫ r) 0) _⦋0⦌,
      Φ.obj (HomotopyCategory.mk y) =
        HomotopyCategory.mk (SSet.yonedaEquiv
          (readModelPoint χ (node e 0 0) m (SSet.const y ≫ intoTotal q e 0 (P ≫ r) 0)
            (fiberVertexBase χ (node e 0 0) (rowPoint q e 0 (P ≫ r) hw 0) (SSet.const y)))))
    (y : (correspondenceFiber r 1) _⦋0⦌) (L : Δ[1] ⊗ Δ[1] ⟶ Z) : Prop :=
  let y₁ := R'.app (op ⦋0⦌) ((adj 1).1.app (op ⦋0⦌) y)
  let y₂ := (adj 0).1.app (op ⦋0⦌) (R.app (op ⦋0⦌) y)
  let w_cell := transportCell P r hfr hfr' hr hr' (adj 0).2 (adj 1).2
  ∃ (u : Edge y₁ y₂)
    (j : Edge ((intoTotal q e 0 (P ≫ r) 0).app (op ⦋0⦌) y₂)
      ((intoTotal q e 1 r 0).app (op ⦋0⦌) (R.app (op ⦋0⦌) y))),
    homMk u = w_cell.app (HomotopyCategory.mk y) ∧
    IsCartesianEdge q (SSet.yonedaEquiv.symm j.edge) ∧
    MixedBoundary (q ≫ χ) (asUnstraightened m) (lowerTriangle ≫ L) ∧
    VerticalUpperFaceSubstituted (q ≫ χ) (asUnstraightened m)
      (SSet.yonedaEquiv.symm (u.map (intoTotal q e 0 (P ≫ r) 0)).edge)
      (SSet.yonedaEquiv.symm j.edge) (stdSimplex.δ 2 ≫ lowerTriangle ≫ L)
      (stdSimplex.δ 1 ≫ column e 0 ≫ χ)
      Φ (transposedValueChart χ (node e 0 0) (columnZeroBase_eq e χ))
      (w_cell.app (HomotopyCategory.mk y))
      (eqToIso (hΦ_obj y₁)) (eqToIso (hΦ_obj y₂))

set_option maxHeartbeats 400000 in
/-- From `CornerEdge.LiftedUpperFaceComponent`, substitute the genuine classifier reader `Φ`
on `w.app (HomotopyCategory.mk y)` directly into `CellVertical.VerticalClass.upperFace` with
pure `eqToIso` endpoint casts (`VerticalUpperFaceSubstituted`, from which
`ArrowChartAgreement.eqToHom_alignment` extracts pure `eqToHom` alignment along any functor `E`). -/
private theorem LiftedUpperFaceComponent.readerUpperFace
    (D : HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint χ (node e 0 0))) ⥤ HomotopyCategory (modelAt χ (node e 0 0)))
    (hD : ReadsUniversalFiberEdges χ (node e 0 0) D)
    (Φ : HomotopyCategory (correspondenceFiber (P ≫ r) 0) ⥤
      HomotopyCategory (modelAt χ (node e 0 0)))
    (hΦ_obj : ∀ y : (correspondenceFiber (P ≫ r) 0) _⦋0⦌,
      Φ.obj (HomotopyCategory.mk y) =
        HomotopyCategory.mk (SSet.yonedaEquiv
          (readModelPoint χ (node e 0 0) m (SSet.const y ≫ intoTotal q e 0 (P ≫ r) 0)
            (fiberVertexBase χ (node e 0 0) (rowPoint q e 0 (P ≫ r) hw 0) (SSet.const y)))))
    (hΦ_map : ∀ {y₁ y₂ : (correspondenceFiber (P ≫ r) 0) _⦋0⦌} (u : Edge y₁ y₂),
      Φ.map (homMk u) =
        eqToHom (hΦ_obj y₁) ≫
          homMk (fiberReadTypedEdge χ m (node e 0 0) (rowPoint q e 0 (P ≫ r) hw 0) u) ≫
          eqToHom (hΦ_obj y₂).symm)
    (y : (correspondenceFiber r 1) _⦋0⦌) (L : Δ[1] ⊗ Δ[1] ⟶ Z)
    (hL : LiftedUpperFaceComponent q e χ hf m hm P r hw hfr hfr' hr hr' adj D hD.1 y L) :
    LiftedReaderUpperFaceComponent q e χ m P r hw hfr hfr' hr hr' adj Φ hΦ_obj y L := by
  obtain ⟨u, j, hf_col, hu, hj, hb, hv, hagr⟩ := hL
  have agreement := readerUpperFaceAgreement q e χ hf m hm (P ≫ r) hw D hD Φ hΦ_obj
    hΦ_map _ (columnZeroBase_eq e χ) hf_col hagr
  exact ⟨u, j, hu, hj, hb,
    verticalUpperFaceSubstituted_of_chartAgreement (q ≫ χ) (asUnstraightened m)
      _ _ _ _ hv Φ _ _ _ _ (fun _ ↦ agreement)⟩

/-- Bundled `ReadsRowCorner` form of `LiftedReaderUpperFaceComponent` so callers with
`P := transport q e H h` pass `hΦ` without projecting `hΦ.1` across `let`-bound `P`. -/
private def LiftedReadsUpperFaceComponent
    (Φ : HomotopyCategory (correspondenceFiber (P ≫ r) 0) ⥤
      HomotopyCategory (modelAt χ (node e 0 0)))
    (hΦ : ReadsRowCorner q e χ m 0 (P ≫ r) hw 0 Φ)
    (y : (correspondenceFiber r 1) _⦋0⦌) (L : Δ[1] ⊗ Δ[1] ⟶ Z) : Prop :=
  LiftedReaderUpperFaceComponent q e χ m P r hw hfr hfr' hr hr' adj Φ hΦ.1 y L

private theorem LiftedUpperFaceComponent.readerUpperFace_of_reads
    (D : HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint χ (node e 0 0))) ⥤ HomotopyCategory (modelAt χ (node e 0 0)))
    (hD : ReadsUniversalFiberEdges χ (node e 0 0) D)
    (Φ : HomotopyCategory (correspondenceFiber (P ≫ r) 0) ⥤
      HomotopyCategory (modelAt χ (node e 0 0)))
    (hΦ : ReadsRowCorner q e χ m 0 (P ≫ r) hw 0 Φ)
    (y : (correspondenceFiber r 1) _⦋0⦌) (L : Δ[1] ⊗ Δ[1] ⟶ Z)
    (hL : LiftedUpperFaceComponent q e χ hf m hm P r hw hfr hfr' hr hr' adj D hD.1 y L) :
    LiftedReadsUpperFaceComponent q e χ m P r hw hfr hfr' hr hr' adj Φ hΦ y L :=
  hL.readerUpperFace q e χ hf m hm P r hw hfr hfr' hr hr' adj D hD Φ hΦ.1 hΦ.map_eq y L

end
end

/-- Use one lift per vertex for all readers. The same classifier supplies both rows,
including the transported projection `P ≫ r`. -/
private theorem cellCorners_liftedCell_readerUpperFace
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (hclass : IsCartesianClassifiedBy q (inverseImages X))
    (e : Δ[1] ⟶ Base.{u + 2})
    (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
    (h₀ : leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0))
    (hc : ∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H))
    (D : ∀ k i, HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint (inverseImages X) (node e k i))) ⥤
      HomotopyCategory (modelAt (inverseImages X) (node e k i)))
    (hD : ∀ k i, ReadsUniversalFiberEdges (inverseImages X) (node e k i) (D k i)) :
    let χ := inverseImages X
    let P := transport q e H h
    let r := pullback.snd q (row e 1)
    let hw := transport_proj q e H h
    let hfr : IsCartesianFibration r :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
    let hfr' : IsCartesianFibration (P ≫ r) := by
      unfold P r
      rw [transport_proj]
      exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
    let a := verticalAdjunction q e hq H h h₀ hc
    ∃ (f : Z ⟶ pullback ambientUniversalProjection.{u + 1}.hom χ)
      (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{u + 1})
      (hf : f ≫ pullback.snd _ χ = q),
      m.left = f ≫ pullback.fst _ χ ∧
      SimplicialMap.IsCategoricalEquivalence f ∧
      (∀ i (Φ₁ : HomotopyCategory (correspondenceFiber r i) ⥤
          HomotopyCategory (modelAt χ (node e 1 i))),
        ReadsRowCorner q e χ m 1 r rfl i Φ₁ →
        Nonempty (rowCornerFunctor q e χ hf 1 r rfl i ≅ Φ₁) ∧ Φ₁.IsEquivalence) ∧
      (∀ i (Φ₀ : HomotopyCategory (correspondenceFiber (P ≫ r) i) ⥤
          HomotopyCategory (modelAt χ (node e 0 i))),
        ReadsRowCorner q e χ m 0 (P ≫ r) hw i Φ₀ →
        Nonempty (rowCornerFunctor q e χ hf 0 (P ≫ r) hw i ≅ Φ₀) ∧
          Φ₀.IsEquivalence) ∧
      ∀ y : (correspondenceFiber r 1) _⦋0⦌,
        ∃ L : Δ[1] ⊗ Δ[1] ⟶ Z,
          L ≫ q = square e ∧ CartesianSides q L ∧
          ∀ (Φ₀₀ : HomotopyCategory (correspondenceFiber (P ≫ r) 0) ⥤
              HomotopyCategory (modelAt χ (node e 0 0)))
            (hΦ₀₀ : ReadsRowCorner q e χ m 0 (P ≫ r) hw 0 Φ₀₀),
            LiftedReadsUpperFaceComponent q e χ m P r hw hfr hfr'
              (rightTransport r hfr).choose_spec
              (rightTransport (P ≫ r) hfr').choose_spec a Φ₀₀ hΦ₀₀ y L := by
  intro χ P r hw hfr hfr' a
  obtain ⟨f, m, hf, hm, he, _, hlifts⟩ :=
    cellCorners_liftedCell_upperFace X q hq hclass e H h h₀ hc (D 0 0) (hD 0 0)
  refine ⟨f, m, hf, hm, he, ?_, ?_, ?_⟩
  · intro i Φ₁ hΦ₁
    exact ⟨⟨rowCornerReaderIso_of_reads q e χ hf m hm 1 r rfl i (D 1 i) (hD 1 i) Φ₁ hΦ₁⟩,
      isEquivalence_of_readsRowCorner q e χ hf m hm hq.1 he 1 r rfl i (D 1 i) (hD 1 i) Φ₁ hΦ₁⟩
  · intro i Φ₀ hΦ₀
    exact ⟨⟨rowCornerReaderIso_of_reads q e χ hf m hm 0 (P ≫ r) hw i (D 0 i) (hD 0 i) Φ₀ hΦ₀⟩,
      isEquivalence_of_readsRowCorner q e χ hf m hm hq.1 he 0 (P ≫ r) hw i (D 0 i) (hD 0 i) Φ₀ hΦ₀⟩
  · intro y
    obtain ⟨L, hLq, hsides, hcomp⟩ := hlifts y
    exact ⟨L, hLq, hsides, fun Φ₀₀ hΦ₀₀ ↦
      hcomp.readerUpperFace_of_reads q e χ hf m hm P r hw hfr hfr'
        (rightTransport r hfr).choose_spec
        (rightTransport (P ≫ r) hfr').choose_spec a (D 0 0) (hD 0 0) Φ₀₀ hΦ₀₀ y L⟩

/-! ### Moving witnesses -/

/-- Conjugation on the nondegenerate edge of the walking arrow, with its
nonisomorphic endpoints. -/
private theorem chartReader_interval :
    let K := (Δ[1] : SSet.{0})
    let v₀ : K _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let v₁ : K _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
    ∃ (e₀₁ : Edge v₀ v₁) (α : 𝟭 (HomotopyCategory K) ≅ 𝟭 (HomotopyCategory K)),
      ¬ Nonempty (HomotopyCategory.mk v₀ ≅ HomotopyCategory.mk v₁) ∧
      (α.app (.mk v₀)).inv ≫ (𝟭 (HomotopyCategory K)).map (homMk e₀₁) ≫
        (α.app (.mk v₁)).hom = homMk e₀₁ := by
  intro K v₀ v₁
  let e₀₁ : Edge v₀ v₁ := Edge.mk (SSet.yonedaEquiv (𝟙 K))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_one_eq_const,
        SSet.yonedaEquiv_const])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_zero_eq_const,
        SSet.yonedaEquiv_const])
  let α := homotopyCategoryNatIso (K := K) (F := 𝟭 _) (G := 𝟭 _)
    (fun y ↦ Iso.refl (HomotopyCategory.mk y))
    (fun _ ↦ by simp)
  refine ⟨e₀₁, α, ?_, ?_⟩
  · rintro ⟨iso⟩
    obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom iso.inv
    let w : K ⟶ K := SSet.yonedaEquiv.symm e.edge
    have hw1 : (stdSimplex.δ (1 : Fin 2) ≫ w).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v₁ := by
      have h := stdSimplex.δ_comp_yonedaEquiv_symm e.edge (1 : Fin 2)
      rw [e.src_eq, SSet.yonedaEquiv_symm_zero] at h
      exact congrFun (congrArg (fun k ↦ (k.app (op ⦋0⦌) : _ → _)) h) _
    have hw0 : (stdSimplex.δ (0 : Fin 2) ≫ w).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v₀ := by
      have h := stdSimplex.δ_comp_yonedaEquiv_symm e.edge (0 : Fin 2)
      rw [e.tgt_eq, SSet.yonedaEquiv_symm_zero] at h
      exact congrFun (congrArg (fun k ↦ (k.app (op ⦋0⦌) : _ → _)) h) _
    rcases stdSimplex_one_edge_eq_id_or_const w with hw | ⟨k, hw⟩
    · rw [hw, Category.comp_id, stdSimplex.δ_one_eq_const] at hw1
      exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective hw1)
    · rw [hw, SSet.comp_const] at hw1 hw0
      exact (by decide : (1 : Fin 2) ≠ 0)
        (stdSimplex.obj₀Equiv.symm.injective (hw1.symm.trans hw0))
  · have h := chartReader_conj α (homMk e₀₁) (Iso.refl _) (Iso.refl _) rfl rfl rfl rfl
    rw [homotopyCategoryNatIso_app_mk, homotopyCategoryNatIso_app_mk]
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
    exact h

private theorem chartReader_movingArrow
    {W M : SSet.{1}}
    (hM : M = (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}))
    (G : HomotopyCategory W ⥤ HomotopyCategory M) (hG : G.IsEquivalence) :
    ∃ a b : HomotopyCategory W, Nonempty (a ⟶ b) ∧ ¬ Nonempty (G.obj a ≅ G.obj b) := by
  subst hM
  obtain ⟨e, _, hne, _⟩ := chartReader_interval
  let v₀ : HomotopyCategory ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})) :=
    HomotopyCategory.mk (ULift.up (stdSimplex.obj₀Equiv.symm 0))
  let v₁ : HomotopyCategory ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})) :=
    HomotopyCategory.mk (ULift.up (stdSimplex.obj₀Equiv.symm 1))
  let arrow : v₀ ⟶ v₁ := homMk (edgeULiftUp.{1} e)
  refine ⟨G.objPreimage v₀, G.objPreimage v₁,
    ⟨G.preimage ((G.objObjPreimageIso v₀).hom ≫ arrow ≫ (G.objObjPreimageIso v₁).inv)⟩, ?_⟩
  rintro ⟨iso⟩
  have isov : v₀ ≅ v₁ := (G.objObjPreimageIso v₀).symm ≪≫ iso ≪≫ G.objObjPreimageIso v₁
  exact hne ⟨(homotopyCategoryULiftDown.{1} (Δ[1] : SSet.{0})).mapIso isov⟩

-- The universal fiber classifying the walking arrow tests the actual corner
-- comparison. The image of the moving arrow has nonisomorphic endpoints.
example :
    let C₁ : SmallQuasicategory.{0} := ⟨(Δ[1] : SSet.{0}), inferInstance⟩
    let x₀ : (ambientOppositeCatInfinity.{0}) _⦋0⦌ :=
      (coherentNerveVertexEquiv ambientOppositeQuasicategories.{0}).symm (op C₁)
    let S := (Δ[0] : SSet.{1})
    let s₀ : S _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let χ : S ⟶ ambientOppositeCatInfinity.{0} := SSet.const x₀
    let Z := pullback ambientUniversalProjection.{0}.hom χ
    let q : Z ⟶ S := pullback.snd ambientUniversalProjection.{0}.hom χ
    let hf : (𝟙 Z) ≫ pullback.snd _ χ = q := Category.id_comp q
    let m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{0} :=
      Over.homMk (pullback.fst _ χ) pullback.condition
    let _hm : m.left = (𝟙 Z) ≫ pullback.fst _ χ := (Category.id_comp _).symm
    let pb : IsPullback (𝟙 Z) q q (SSet.const s₀) :=
      (stdSimplex.isTerminalObj₀.hom_ext (SSet.const s₀) (𝟙 S)).symm ▸ IsPullback.of_id_fst
    ∀ (D : HomotopyCategory
        (pullback ambientUniversalProjection.{0}.hom (universalPoint χ s₀)) ⥤
        HomotopyCategory (modelAt χ s₀))
      (_hD : ReadsUniversalFiberEdges χ s₀ D)
      (Φ : HomotopyCategory Z ⥤ HomotopyCategory (modelAt χ s₀))
      (_hΦ : ReadsFiberCorner (q := q) χ m s₀ pb Φ),
      Nonempty (fiberCornerFunctor χ hf s₀ pb ≅ Φ) ∧
      Φ.IsEquivalence ∧
      ∃ a b : HomotopyCategory Z, Nonempty (a ⟶ b) ∧ ¬ Nonempty (Φ.obj a ≅ Φ.obj b) := by
  intro C₁ x₀ S s₀ χ Z q hf m hm pb
  have hq : IsCartesianFibration q :=
    isCartesianFibration_of_isPullback
      (IsPullback.of_hasPullback ambientUniversalProjection.{0}.hom χ)
      isCartesianFibration_ambientUniversalProjection
  have hmodel : modelAt χ s₀ = (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}) := by
    have hconst : (SSet.const (χ.app (op ⦋0⦌) s₀) : Δ[0] ⟶ _) = SSet.const x₀ :=
      (SSet.const_comp s₀ χ).symm.trans (SSet.comp_const (SSet.const s₀) x₀)
    dsimp only [modelAt]
    rw [hconst, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  intro D hD Φ hΦ
  have hΦ_eq : Φ.IsEquivalence :=
    isEquivalence_of_readsFiberCorner (q := q) χ hf m hm s₀ pb hq (.of_isIso (𝟙 Z))
      D hD Φ hΦ
  exact ⟨⟨fiberCornerReaderIso_of_reads (q := q) χ hf m hm s₀ pb D hD Φ hΦ⟩, hΦ_eq,
    chartReader_movingArrow hmodel Φ hΦ_eq⟩

end
end HigherToposTheory.ShiftSection
