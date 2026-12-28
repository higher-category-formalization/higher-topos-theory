module

public import HigherToposTheory.Chapter7.CompactArrowCommaDegrees
public import HigherToposTheory.Chapter7.CompactArrowCommaRelativeHom
public import HigherToposTheory.Chapter6.SliceTautologicalArrow
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
import all HigherToposTheory.Chapter7.CompactArrowCommaDegrees
import all HigherToposTheory.Chapter7.CompactArrowCommaRelativeHom
import HigherToposTheory.Chapter3.CartesianCotensorRestriction
import HigherToposTheory.Chapter3.CartesianCategoricalEquivalenceBaseChange
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import all HigherToposTheory.Chapter2.RightFibrationSimplexFiber
import all HigherToposTheory.Chapter5.TruncatedMorphisms

/-!
# The original compact comma family with prescribed endpoints

The two literal face maps of degree one give the family of arrows between
any two chosen endpoint sections over the same slice. Comparing the face
maps with restriction to the discrete boundary retains the original
projection to the topos.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory SliceClassification
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Pull back the two literal face maps along the two chosen endpoint
families. The degree-zero isomorphism makes their target the original
Cartesian compact comma core. -/
@[expose] def originalFixedEndpointFamily {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F W : Y _⦋0⦌)
    (s t : sliceOver W ⟶ compactArrowCommaCore F) : Over (sliceOver W) :=
  let hp := isCartesianFibration_compactArrowPointCommaBase hY F
  let i := (compactArrowCommaDegreeZeroIso hY F).hom.left
  let f := relativeDiagramCoreRestrict hp (stdSimplex.δ (1 : Fin 2)) ≫ i
  let g := relativeDiagramCoreRestrict hp (stdSimplex.δ (0 : Fin 2)) ≫ i
  Over.mk (pullback.snd (lift f g) (lift s t))

private theorem compactArrowCommaDegreeZeroIso_coordinates
    {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    let p := compactArrowPointCommaBase Y F
    (compactArrowCommaDegreeZeroIso hY F).hom.left ≫ (cartesianEdgeSubcomplex p).ι =
      (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p Δ[0])).ι ≫
        relativeDiagramForgetBase p Δ[0] ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm 0) (compactArrowPointComma Y F) := by
  intro p
  let i := relativeDiagramPointIso p
  change cartesianCoreMap i.hom.left (HigherToposTheory.MarkedSSet.isCartesianEdge_iso_hom i) ≫
    (cartesianEdgeSubcomplex p).ι = _
  rw [cartesianCoreMap_ι]
  have h : i.hom.left = relativeDiagramForgetBase p Δ[0] ≫
      pointCotensorNatIso.hom.app (compactArrowPointComma Y F) := rfl
  rw [h, pointCotensorNatIso_hom_app]
  rfl


/-- The two-face fibre over an actual probe is the strict mapping core
of the original endpoint objects at that probe. -/
theorem exists_originalCompactDegreeOneFiberIso
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    {F W : Y _⦋0⦌} (s t : Over.mk (sliceProj W) ⟶ Over.mk (compactArrowCommaCoreBase F))
    (z : (sliceOver W) _⦋0⦌) :
    let p := compactArrowPointCommaBase Y F
    let b := SSet.const (X := (Δ[0] : SSet.{u + 1})) ((sliceProj W).app (op ⦋0⦌) z)
    let C := pullback p b
    let ι := (cartesianEdgeSubcomplex p).ι
    let D := originalFixedEndpointFamily hY F W s.left t.left
    let v := SSet.const (X := (Δ[0] : SSet.{u + 1})) z
    ∀ (x y : C _⦋0⦌),
      SSet.const (X := Δ[0]) x ≫ pullback.fst p b = v ≫ s.left ≫ ι →
      SSet.const (X := Δ[0]) y ≫ pullback.fst p b = v ≫ t.left ≫ ι →
      ∃ e : pullback D.hom v ≅ fixedEndpointArrowCore x y,
        e.hom ≫ fixedEndpointArrowCoreArrow x y ≫ (ihom (Δ[1] : SSet.{u + 1})).map (pullback.fst p b) =
          pullback.fst D.hom v ≫ pullback.fst _ _ ≫
            (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p Δ[1])).ι ≫
              relativeDiagramForgetBase p Δ[1] := by
  intro p b C ι D v x y hx hy
  let I : SSet.{u + 1} := Δ[1]
  let E := compactArrowPointComma Y F
  let hp := isCartesianFibration_compactArrowPointCommaBase hY F
  let i := (compactArrowCommaDegreeZeroIso hY F).hom.left
  let r₀ := relativeDiagramCoreRestrict hp (stdSimplex.δ (1 : Fin 2)) ≫ i
  let r₁ := relativeDiagramCoreRestrict hp (stdSimplex.δ (0 : Fin 2)) ≫ i
  let R := relativeDiagramCoreBase p I
  let R' := pullback R b
  let L := fixedEndpointArrowCore x y
  let A := pullback D.hom v
  let ρ := pullback.fst D.hom v
  let d : D.left ⟶ relativeDiagramCore p I := pullback.fst (lift r₀ r₁) (lift s.left t.left)
  let o := (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p I)).ι ≫ relativeDiagramForgetBase p I
  let j := relativeDiagramCoreFiberIso hp I b
  let c := pullback.fst p b
  let core := (equivalenceCore ((ihom I).obj C)).ι
  let f : L ⟶ _ := pullback.fst (equivalenceCoreMap (arrowEndpoints C)) (endpointCorePoint x y)
  let Φ := j.inv ≫ pullback.fst R b
  have hΦ : Φ ≫ o = core ≫ (ihom I).map c := by
    have h := congrArg (j.inv ≫ ·) (relativeDiagramCoreFiberIso_hom_fst hp I b)
    change j.inv ≫ j.hom ≫ core ≫ (ihom I).map c = j.inv ≫ pullback.fst R b ≫ o at h
    rw [Iso.inv_hom_id_assoc, ← Category.assoc j.inv] at h
    exact h.symm
  have hCoord {K : SSet.{u + 1}} (g : K ⟶ relativeDiagramCore p I) (δ : (Δ[0] : SSet.{u + 1}) ⟶ I) :
      g ≫ relativeDiagramCoreRestrict hp δ ≫ i ≫ ι =
        g ≫ o ≫ evalAtVertex (δ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) E := by
    dsimp only [i, ι, o]
    rw [compactArrowCommaDegreeZeroIso_coordinates, relativeDiagramCoreRestrict_ι_assoc,
      leftFibrationCotensorMap_relativeDiagramForgetBase_assoc, SliceClassification.pre_evaluation, Category.assoc]
  have hΦ₀ : Φ ≫ r₀ ≫ ι = core ≫ arrowEndpoint C 0 ≫ c := by
    rw [show Φ ≫ r₀ ≫ ι = _ from hCoord Φ (stdSimplex.δ (1 : Fin 2)), ← Category.assoc Φ, hΦ,
      Category.assoc, ihom_map_comp_evalAtVertex]
    rfl
  have hΦ₁ : Φ ≫ r₁ ≫ ι = core ≫ arrowEndpoint C 1 ≫ c := by
    rw [show Φ ≫ r₁ ≫ ι = _ from hCoord Φ (stdSimplex.δ (0 : Fin 2)), ← Category.assoc Φ, hΦ,
      Category.assoc, ihom_map_comp_evalAtVertex]
    rfl
  let xy : (C ⊗ C) _⦋0⦌ := (x,y)
  have hxy₀ (K : SSet.{u + 1}) : SSet.const (X := K) xy ≫ fst C C = SSet.const x := SSet.const_comp _ _
  have hxy₁ (K : SSet.{u + 1}) : SSet.const (X := K) xy ≫ snd C C = SSet.const y := SSet.const_comp _ _
  have hfPair : f ≫ core ≫ arrowEndpoints C = SSet.const xy := by
    rw [← equivalenceCoreMap_ι, ← Category.assoc, show f ≫ equivalenceCoreMap (arrowEndpoints C) =
      pullback.snd _ _ ≫ endpointCorePoint x y from pullback.condition,
      Category.assoc, endpointCorePoint_ι, SSet.comp_const]
  have hf₀ : f ≫ Φ ≫ r₀ = stdSimplex.isTerminalObj₀.from L ≫ v ≫ s.left := by
    apply (cancel_mono ι).1
    have h := congrArg (· ≫ fst C C) hfPair
    rw [Category.assoc, Category.assoc, arrowEndpoints, lift_fst, hxy₀] at h
    simp only [Category.assoc, hΦ₀, ← hx]
    rw [reassoc_of% h, ← Category.assoc (stdSimplex.isTerminalObj₀.from L), SSet.comp_const]
  have hf₁ : f ≫ Φ ≫ r₁ = stdSimplex.isTerminalObj₀.from L ≫ v ≫ t.left := by
    apply (cancel_mono ι).1
    have h := congrArg (· ≫ snd C C) hfPair
    rw [Category.assoc, Category.assoc, arrowEndpoints, lift_snd, hxy₁] at h
    simp only [Category.assoc, hΦ₁, ← hy]
    rw [reassoc_of% h, ← Category.assoc (stdSimplex.isTerminalObj₀.from L), SSet.comp_const]
  let F₀ : L ⟶ D.left := pullback.lift (f ≫ Φ) (stdSimplex.isTerminalObj₀.from L ≫ v) (by
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, lift_fst] using hf₀
    · simpa only [Category.assoc, lift_snd] using hf₁)
  have hF₀ : F₀ ≫ d = f ≫ Φ := pullback.lift_fst _ _ _
  let F₁ : L ⟶ A := pullback.lift F₀ (stdSimplex.isTerminalObj₀.from _) (pullback.lift_snd _ _ _)
  have hF₁ : F₁ ≫ ρ = F₀ := pullback.lift_fst _ _ _
  have hF : F₁ ≫ ρ ≫ d = f ≫ Φ := by rw [← Category.assoc, hF₁, hF₀]
  have hd₀ : d ≫ r₀ = D.hom ≫ s.left := by
    have h : d ≫ lift r₀ r₁ = D.hom ≫ lift s.left t.left := pullback.condition
    simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) h
  have hd₁ : d ≫ r₁ = D.hom ≫ t.left := by
    have h : d ≫ lift r₀ r₁ = D.hom ≫ lift s.left t.left := pullback.condition
    simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) h
  have hd : d ≫ R = D.hom ≫ sliceProj W := by
    have h := congrArg (· ≫ compactArrowCommaCoreBase F) hd₀
    have hj : i ≫ compactArrowCommaCoreBase F = relativeDiagramCoreBase p Δ[0] :=
      Over.w (compactArrowCommaDegreeZeroIso hY F).hom
    have hs : s.left ≫ compactArrowCommaCoreBase F = sliceProj W := Over.w s
    simp only [r₀, Category.assoc, hj, hs] at h
    have hface := relativeDiagramCoreRestrict_base hp (stdSimplex.δ (1 : Fin 2))
    exact (congrArg (d ≫ ·) hface).symm.trans h
  have hρ : ρ ≫ D.hom = pullback.snd D.hom v ≫ v := pullback.condition
  let G₀ : A ⟶ R' := pullback.lift (ρ ≫ d) (pullback.snd D.hom v) (by
    rw [Category.assoc, hd, ← Category.assoc, hρ, Category.assoc, SSet.const_comp])
  have hG₀ : G₀ ≫ pullback.fst R b = ρ ≫ d := pullback.lift_fst _ _ _
  let g := G₀ ≫ j.hom
  have hg : g ≫ Φ = ρ ≫ d := by rw [Category.assoc, Iso.hom_inv_id_assoc, hG₀]
  let : Mono b := stdSimplex.isTerminalObj₀.mono_from b
  let : Mono c := (IsPullback.of_hasPullback _ _).mono_fst_of_mono
  have hgPair : g ≫ equivalenceCoreMap (arrowEndpoints C) =
      stdSimplex.isTerminalObj₀.from A ≫ endpointCorePoint x y := by
    apply (cancel_mono (equivalenceCore (C ⊗ C)).ι).1
    rw [Category.assoc g, equivalenceCoreMap_ι,
      Category.assoc (stdSimplex.isTerminalObj₀.from A), endpointCorePoint_ι]
    apply CartesianMonoidalCategory.hom_ext
    · apply (cancel_mono c).1
      change ((g ≫ core ≫ arrowEndpoints C) ≫ fst C C) ≫ c =
        ((stdSimplex.isTerminalObj₀.from A ≫ SSet.const xy) ≫ fst C C) ≫ c
      simp only [Category.assoc, arrowEndpoints, lift_fst_assoc, hxy₀]
      rw [← hΦ₀, ← Category.assoc g, hg, Category.assoc, ← Category.assoc d, hd₀]
      simp only [Category.assoc]
      rw [← Category.assoc ρ (D.hom), hρ, Category.assoc, ← hx]
      exact congrArg (fun a : A ⟶ Δ[0] ↦ a ≫ _ ≫ c) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · apply (cancel_mono c).1
      change ((g ≫ core ≫ arrowEndpoints C) ≫ snd C C) ≫ c =
        ((stdSimplex.isTerminalObj₀.from A ≫ SSet.const xy) ≫ snd C C) ≫ c
      simp only [Category.assoc, arrowEndpoints, lift_snd_assoc, hxy₁]
      rw [← hΦ₁, ← Category.assoc g, hg, Category.assoc, ← Category.assoc d, hd₁]
      simp only [Category.assoc]
      rw [← Category.assoc ρ (D.hom), hρ, Category.assoc, ← hy]
      exact congrArg (fun a : A ⟶ Δ[0] ↦ a ≫ _ ≫ c) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let G : A ⟶ L := pullback.lift g (stdSimplex.isTerminalObj₀.from _) hgPair
  have hG : G ≫ f = g := pullback.lift_fst _ _ _
  let : Mono v := stdSimplex.isTerminalObj₀.mono_from v
  let : Mono ρ := (IsPullback.of_hasPullback _ _).mono_fst_of_mono
  let i' : A ≅ L := ⟨G,F₁, by
    apply (cancel_mono ρ).1
    apply pullback.hom_ext
    · change ((G ≫ F₁) ≫ ρ) ≫ d = ((𝟙 A) ≫ ρ) ≫ d
      rw [Category.assoc (G ≫ F₁), Category.assoc G, hF, ← Category.assoc G, hG, hg, Category.id_comp]
    · change ((G ≫ F₁) ≫ ρ) ≫ D.hom = ((𝟙 A) ≫ ρ) ≫ D.hom
      rw [Category.assoc G F₁, Category.assoc G, hF₁, Category.id_comp, hρ]
      have hFq : F₀ ≫ D.hom = stdSimplex.isTerminalObj₀.from L ≫ v := pullback.lift_snd _ _ _
      rw [hFq, ← Category.assoc G]
      exact congrArg (· ≫ v) (stdSimplex.isTerminalObj₀.hom_ext _ _),
    by
      apply pullback.hom_ext
      · change (F₁ ≫ G) ≫ f = 𝟙 L ≫ f
        have hmono : Mono Φ := mono_comp _ _
        apply (cancel_mono Φ).1
        rw [Category.assoc (F₁ ≫ G), Category.assoc F₁, ← Category.assoc G, hG, hg, hF, Category.id_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨i', ?_⟩
  change G ≫ f ≫ core ≫ (ihom I).map c = ρ ≫ d ≫ o
  rw [← Category.assoc G, hG, ← hΦ, ← Category.assoc g, hg, Category.assoc]

section Endpoints

variable {E B K L : SSet.{u}} {p : E ⟶ B}

private def twoVertexIso :
    ((Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u})) ≅ (boundary.{u} 1 : SSet.{u}) where
  hom := coprod.desc boundaryOneInl boundaryOneInr
  inv := isPushout_boundaryOne.desc coprod.inl coprod.inr (Subcomplex.isInitialBot.hom_ext _ _)
  hom_inv_id := coprod.hom_ext
    (by rw [coprod.inl_desc_assoc, isPushout_boundaryOne.inl_desc, Category.comp_id])
    (by rw [coprod.inr_desc_assoc, isPushout_boundaryOne.inr_desc, Category.comp_id])
  inv_hom_id := isPushout_boundaryOne.hom_ext
    (by rw [isPushout_boundaryOne.inl_desc_assoc, coprod.inl_desc, Category.comp_id])
    (by rw [isPushout_boundaryOne.inr_desc_assoc, coprod.inr_desc, Category.comp_id])

private def vertexPairInclusion :
    ((Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u})) ⟶ (Δ[1] : SSet.{u}) :=
  twoVertexIso.hom ≫ (boundary.{u} 1).ι

private instance : Mono vertexPairInclusion.{u} := by
  unfold vertexPairInclusion
  infer_instance

private theorem vertexPairInclusion_inl :
    coprod.inl ≫ vertexPairInclusion.{u} = stdSimplex.δ (1 : Fin 2) := by
  rw [vertexPairInclusion, ← Category.assoc]
  change (coprod.inl ≫ coprod.desc boundaryOneInl.{u} boundaryOneInr.{u}) ≫ _ = _
  rw [coprod.inl_desc, boundaryOneInl_ι]

private theorem vertexPairInclusion_inr :
    coprod.inr ≫ vertexPairInclusion.{u} = stdSimplex.δ (0 : Fin 2) := by
  rw [vertexPairInclusion, ← Category.assoc]
  change (coprod.inr ≫ coprod.desc boundaryOneInl.{u} boundaryOneInr.{u}) ≫ _ = _
  rw [coprod.inr_desc, boundaryOneInr_ι]

private def joinDiagrams {D : SSet.{u}}
    (f : D ⟶ (ihom K).obj E) (g : D ⟶ (ihom L).obj E) :
    D ⟶ (ihom (K ⨿ L)).obj E :=
  curry ((β_ (K ⨿ L) D).hom ≫
    uncurry (coprod.desc (curry ((β_ D K).hom ≫ uncurry f))
      (curry ((β_ D L).hom ≫ uncurry g))))

private theorem joinDiagrams_inl {D : SSet.{u}}
    (f : D ⟶ (ihom K).obj E) (g : D ⟶ (ihom L).obj E) :
    joinDiagrams f g ≫ (pre coprod.inl).app E = f := by
  apply uncurry_injective
  rw [joinDiagrams, uncurry_pre_app, uncurry_curry,
    BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, coprod.inl_desc,
    uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

private theorem joinDiagrams_inr {D : SSet.{u}}
    (f : D ⟶ (ihom K).obj E) (g : D ⟶ (ihom L).obj E) :
    joinDiagrams f g ≫ (pre coprod.inr).app E = g := by
  apply uncurry_injective
  rw [joinDiagrams, uncurry_pre_app, uncurry_curry,
    BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, coprod.inr_desc,
    uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

private theorem coprodDiagram_ext {D : SSet.{u}}
    {f g : D ⟶ (ihom (K ⨿ L)).obj E}
    (hl : f ≫ (pre coprod.inl).app E = g ≫ (pre coprod.inl).app E)
    (hr : f ≫ (pre coprod.inr).app E = g ≫ (pre coprod.inr).app E) : f = g := by
  apply uncurry_injective
  apply (cancel_epi (β_ D (K ⨿ L)).hom).1
  have h (J : SSet.{u}) (a : J ⟶ K ⨿ L) (m : D ⟶ (ihom (K ⨿ L)).obj E) :
      a ≫ curry ((β_ D (K ⨿ L)).hom ≫ uncurry m) =
        curry ((β_ D J).hom ≫ uncurry (m ≫ (pre a).app E)) := by
    rw [← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc, uncurry_pre_app]
  apply curry_injective
  apply coprod.hom_ext
  · rw [h, h, hl]
  · rw [h, h, hr]

private theorem coreRestriction_ext (hp : IsCartesianFibration p) {D : SSet.{u}}
    {f g : D ⟶ relativeDiagramCore p (K ⨿ L)}
    (hl : f ≫ relativeDiagramCoreRestrict hp coprod.inl = g ≫ relativeDiagramCoreRestrict hp coprod.inl)
    (hr : f ≫ relativeDiagramCoreRestrict hp coprod.inr = g ≫ relativeDiagramCoreRestrict hp coprod.inr) :
    f = g := by
  let i := (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p (K ⨿ L))).ι
  apply (cancel_mono i).1
  apply pullback.hom_ext
  · apply coprodDiagram_ext
    · simpa only [Category.assoc, relativeDiagramCoreRestrict_ι_assoc, leftFibrationCotensorMap_relativeDiagramForgetBase] using
        congrArg (· ≫ (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p K)).ι ≫
          relativeDiagramForgetBase p K) hl
    · simpa only [Category.assoc, relativeDiagramCoreRestrict_ι_assoc, leftFibrationCotensorMap_relativeDiagramForgetBase] using
        congrArg (· ≫ (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p L)).ι ≫
          relativeDiagramForgetBase p L) hr
  · simpa only [Category.assoc, relativeDiagramCoreRestrict_base] using
      congrArg (· ≫ relativeDiagramCoreBase p K) hl

set_option backward.isDefEq.respectTransparency false in
private theorem exists_joinCoreDiagrams (hp : IsCartesianFibration p) {D : SSet.{u}}
    (f : D ⟶ relativeDiagramCore p K) (g : D ⟶ relativeDiagramCore p L)
    (w : f ≫ relativeDiagramCoreBase p K = g ≫ relativeDiagramCoreBase p L) :
    ∃ h : D ⟶ relativeDiagramCore p (K ⨿ L),
      h ≫ relativeDiagramCoreRestrict hp coprod.inl = f ∧
      h ≫ relativeDiagramCoreRestrict hp coprod.inr = g := by
  let i (J : SSet.{u}) := (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p J)).ι
  let f₀ := f ≫ i K ≫ relativeDiagramForgetBase p K
  let g₀ := g ≫ i L ≫ relativeDiagramForgetBase p L
  let b := f ≫ relativeDiagramCoreBase p K
  let m := joinDiagrams f₀ g₀
  have over (J : SSet.{u}) (a : D ⟶ relativeDiagramCore p J) :
      (a ≫ i J ≫ relativeDiagramForgetBase p J) ≫ (ihom J).map p =
        (a ≫ relativeDiagramCoreBase p J) ≫ curry (snd J B) := by
    simp only [Category.assoc, i, relativeDiagramCoreBase, relativeDiagramForgetBase, pullback.condition]
  have hm : m ≫ (ihom (K ⨿ L)).map p = b ≫ curry (snd (K ⨿ L) B) := by
    apply coprodDiagram_ext
    · rw [Category.assoc, (pre (coprod.inl : K ⟶ K ⨿ L)).naturality p,
        ← Category.assoc, joinDiagrams_inl, Category.assoc, Category.assoc b, curry_pre_app, whiskerRight_snd]
      exact over K f
    · rw [Category.assoc, (pre (coprod.inr : L ⟶ K ⨿ L)).naturality p,
        ← Category.assoc, joinDiagrams_inr, Category.assoc, Category.assoc b, curry_pre_app, whiskerRight_snd]
      exact (over L g).trans (congrArg (· ≫ curry (snd L B)) w.symm)
  let v : D ⟶ leftFibrationCotensor p (K ⨿ L) := pullback.lift m b hm
  have v_fst : v ≫ relativeDiagramForgetBase p (K ⨿ L) = m := pullback.lift_fst _ _ _
  have v_snd : v ≫ leftFibrationCotensorProjection p (K ⨿ L) = b := pullback.lift_snd _ _ _
  have v_l : v ≫ leftFibrationCotensorMap p coprod.inl = f ≫ i K := by
    apply pullback.hom_ext
    · rw [Category.assoc, leftFibrationCotensorMap_relativeDiagramForgetBase, ← Category.assoc, v_fst, joinDiagrams_inl]
      simp only [f₀, Category.assoc]
    · rw [Category.assoc, leftFibrationCotensorMap_projection, v_snd]
      rfl
  have v_r : v ≫ leftFibrationCotensorMap p coprod.inr = g ≫ i L := by
    apply pullback.hom_ext
    · rw [Category.assoc, leftFibrationCotensorMap_relativeDiagramForgetBase, ← Category.assoc, v_fst, joinDiagrams_inr]
      simp only [g₀, Category.assoc]
    · rw [Category.assoc, leftFibrationCotensorMap_projection, v_snd]
      exact w
  have hv : Subcomplex.range v ≤ cartesianEdgeSubcomplex (leftFibrationCotensorProjection p (K ⨿ L)) := by
    rintro n _ ⟨x, rfl⟩ e
    rw [← SSet.yonedaEquiv_symm_comp, ← Category.assoc]
    let edge := e ≫ SSet.yonedaEquiv.symm x
    change HigherToposTheory.IsCartesianEdge (leftFibrationCotensorProjection p (K ⨿ L)) (edge ≫ v)
    apply (isCartesianEdge_relativeDiagrams_iff hp _ _).2
    intro k
    let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)
    obtain ⟨⟨j⟩, a, rfl⟩ := Limits.Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ev (colimit.isColimit (pair K L))) k
    cases j with
    | left =>
      change HigherToposTheory.IsCartesianEdge p (edge ≫ v ≫ relativeDiagramForgetBase p (K ⨿ L) ≫
        evalAtVertex ((coprod.inl : K ⟶ K ⨿ L).app _ a) E)
      rw [← SliceClassification.pre_evaluation (Z := E) (coprod.inl : K ⟶ K ⨿ L) a, ← leftFibrationCotensorMap_relativeDiagramForgetBase_assoc,
        ← Category.assoc v, v_l]
      simp only [Category.assoc]
      exact (isCartesianEdge_relativeDiagrams_iff hp K _).1
        (isCartesianEdge_comp_cartesianEdgeSubcomplex_ι (edge ≫ f)) a
    | right =>
      change HigherToposTheory.IsCartesianEdge p (edge ≫ v ≫ relativeDiagramForgetBase p (K ⨿ L) ≫
        evalAtVertex ((coprod.inr : L ⟶ K ⨿ L).app _ a) E)
      rw [← SliceClassification.pre_evaluation (Z := E) (coprod.inr : L ⟶ K ⨿ L) a, ← leftFibrationCotensorMap_relativeDiagramForgetBase_assoc,
        ← Category.assoc v, v_r]
      simp only [Category.assoc]
      exact (isCartesianEdge_relativeDiagrams_iff hp L _).1
        (isCartesianEdge_comp_cartesianEdgeSubcomplex_ι (edge ≫ g)) a
  let h := Subcomplex.lift v hv
  have hh : h ≫ i (K ⨿ L) = v := Subcomplex.lift_ι _ _
  refine ⟨h, (cancel_mono (i K)).1 ?_, (cancel_mono (i L)).1 ?_⟩
  · rw [Category.assoc, relativeDiagramCoreRestrict_ι, ← Category.assoc, hh, v_l]
  · rw [Category.assoc, relativeDiagramCoreRestrict_ι, ← Category.assoc, hh, v_r]

/-- Prescribing both of the original face maps over a compatible parameter
keeps the right-fibration lifting property on the original degree-one core. -/
theorem rightFibrations_originalFixedEndpointFamily {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F W : Y _⦋0⦌)
    (s t : Over.mk (sliceProj W) ⟶ Over.mk (compactArrowCommaCoreBase F)) :
    rightFibrations (originalFixedEndpointFamily hY F W s.left t.left).hom := by
  let p := compactArrowPointCommaBase Y F
  let hp := isCartesianFibration_compactArrowPointCommaBase hY F
  let i := compactArrowCommaDegreeZeroIso hY F
  let r := relativeDiagramCoreRestrict hp vertexPairInclusion
  let f := relativeDiagramCoreRestrict hp (stdSimplex.δ (1 : Fin 2)) ≫ i.hom.left
  let g := relativeDiagramCoreRestrict hp (stdSimplex.δ (0 : Fin 2)) ≫ i.hom.left
  let u₀ := lift f g
  let u₁ := lift s.left t.left
  let d := lift (relativeDiagramCoreRestrict hp coprod.inl ≫ i.hom.left)
    (relativeDiagramCoreRestrict hp coprod.inr ≫ i.hom.left)
  have hrd : r ≫ d = u₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [d, u₀, f, lift_fst, Category.assoc]
      dsimp only [r]
      rw [← Category.assoc, ← relativeDiagramCoreRestrict_comp]
      exact congrArg (fun b ↦ relativeDiagramCoreRestrict hp b ≫ i.hom.left)
        vertexPairInclusion_inl.{u + 1}
    · simp only [d, u₀, g, lift_snd, Category.assoc]
      dsimp only [r]
      rw [← Category.assoc, ← relativeDiagramCoreRestrict_comp]
      exact congrArg (fun b ↦ relativeDiagramCoreRestrict hp b ≫ i.hom.left)
        vertexPairInclusion_inr.{u + 1}
  have hs : (s ≫ i.inv).left ≫ relativeDiagramCoreBase p (Δ[0] : SSet.{u + 1}) = sliceProj W :=
    Over.w (s ≫ i.inv)
  have ht : (t ≫ i.inv).left ≫ relativeDiagramCoreBase p (Δ[0] : SSet.{u + 1}) = sliceProj W :=
    Over.w (t ≫ i.inv)
  obtain ⟨h, h₀, h₁⟩ := exists_joinCoreDiagrams hp (s ≫ i.inv).left (t ≫ i.inv).left (hs.trans ht.symm)
  have hi : i.inv.left ≫ i.hom.left = 𝟙 _ :=
    congrArg (fun m ↦ m.left) i.inv_hom_id
  have hd : h ≫ d = u₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [d, u₁, lift_fst, Category.assoc, reassoc_of% h₀, Over.comp_left, hi, Category.comp_id]
    · simp only [d, u₁, lift_snd, Category.assoc, reassoc_of% h₁, Over.comp_left, hi, Category.comp_id]
  have hMono : Mono d := by
    constructor
    intro D v w q
    apply coreRestriction_ext hp
    · have q₀ := congrArg (· ≫ fst _ _) q
      simp only [Category.assoc, d, lift_fst] at q₀
      have : IsIso i.hom.left := (Over.forget Y).map_isIso i.hom
      exact (cancel_mono i.hom.left).1 (by rw [Category.assoc, Category.assoc]; exact q₀)
    · have q₁ := congrArg (· ≫ snd _ _) q
      simp only [Category.assoc, d, lift_snd] at q₁
      have : IsIso i.hom.left := (Over.forget Y).map_isIso i.hom
      exact (cancel_mono i.hom.left).1 (by rw [Category.assoc, Category.assoc]; exact q₁)
  have hpb₀ := IsPullback.of_hasPullback u₀ u₁
  have hcomm : pullback.fst u₀ u₁ ≫ r = pullback.snd u₀ u₁ ≫ h := by
    apply (cancel_mono d).1
    simpa only [Category.assoc, hrd, hd] using hpb₀.w
  have hpb : IsPullback (pullback.fst u₀ u₁) (pullback.snd u₀ u₁) r h := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hcomm) ?_)
    intro c
    let l := hpb₀.lift c.fst c.snd (by rw [← hrd, ← hd, ← Category.assoc, c.condition, Category.assoc])
    refine ⟨l, hpb₀.lift_fst _ _ _, hpb₀.lift_snd _ _ _, ?_⟩
    intro m hF hS
    apply hpb₀.hom_ext
    · exact hF.trans (hpb₀.lift_fst _ _ _).symm
    · exact hS.trans (hpb₀.lift_snd _ _ _).symm
  exact rightFibrations.of_isPullback hpb
    (rightFibrations_cartesianCotensorRestriction hp vertexPairInclusion r
      (relativeDiagramCoreRestrict_ι hp vertexPairInclusion))

/-- The actual discrete pair of relative diagrams is the strict product
over the original parameter of the two degree-zero cores. -/
theorem exists_compactCommaPairCoreIso
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    let p := compactArrowPointCommaBase Y F
    let L := (Δ[0] : SSet.{u + 1}) ⨿ Δ[0]
    let q := compactArrowCommaCoreBase F
    let hp := isCartesianFibration_compactArrowPointCommaBase hY F
    let i := compactArrowCommaDegreeZeroIso hY F
    ∃ j : relativeDiagramCore p L ≅ pullback q q,
      j.hom ≫ pullback.fst q q = relativeDiagramCoreRestrict hp coprod.inl ≫ i.hom.left ∧
      j.hom ≫ pullback.snd q q = relativeDiagramCoreRestrict hp coprod.inr ≫ i.hom.left := by
  intro p L q hp i
  let c₀ := relativeDiagramCoreRestrict hp (coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ L)
  let c₁ := relativeDiagramCoreRestrict hp (coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ L)
  let Z := pullback q q
  let P := relativeDiagramCore p L
  let s : P ⟶ compactArrowCommaCore F := c₀ ≫ i.hom.left
  let t : P ⟶ compactArrowCommaCore F := c₁ ≫ i.hom.left
  have hi : i.hom.left ≫ q = relativeDiagramCoreBase p Δ[0] := i.hom.w
  have hi' : i.inv.left ≫ relativeDiagramCoreBase p Δ[0] = q := i.inv.w
  have h₀ : s ≫ q = relativeDiagramCoreBase p L := by
    rw [Category.assoc, hi, relativeDiagramCoreRestrict_base]
  have h₁ : t ≫ q = relativeDiagramCoreBase p L := by
    rw [Category.assoc, hi, relativeDiagramCoreRestrict_base]
  let f : P ⟶ Z := pullback.lift s t (h₀.trans h₁.symm)
  have hf₀ : f ≫ pullback.fst q q = s := pullback.lift_fst _ _ _
  have hf₁ : f ≫ pullback.snd q q = t := pullback.lift_snd _ _ _
  let u₀ : Z ⟶ relativeDiagramCore p Δ[0] := pullback.fst q q ≫ i.inv.left
  let u₁ : Z ⟶ relativeDiagramCore p Δ[0] := pullback.snd q q ≫ i.inv.left
  have hu : u₀ ≫ relativeDiagramCoreBase p Δ[0] = u₁ ≫ relativeDiagramCoreBase p Δ[0] := by
    rw [Category.assoc, Category.assoc, hi']
    exact pullback.condition
  obtain ⟨g, hg₀, hg₁⟩ := exists_joinCoreDiagrams hp u₀ u₁ hu
  have hi₀ : i.hom.left ≫ i.inv.left = 𝟙 (relativeDiagramCore p Δ[0]) :=
    congrArg Over.Hom.left i.hom_inv_id
  have hi₁ : i.inv.left ≫ i.hom.left = 𝟙 (compactArrowCommaCore F) :=
    congrArg Over.Hom.left i.inv_hom_id
  refine ⟨⟨f, g, ?_, ?_⟩, hf₀, hf₁⟩
  · apply coreRestriction_ext hp
    · change (f ≫ g) ≫ c₀ = 𝟙 P ≫ c₀
      rw [Category.assoc, show g ≫ c₀ = u₀ from hg₀]
      dsimp only [u₀]
      rw [← Category.assoc f, hf₀]
      dsimp only [s]
      rw [Category.assoc, hi₀, Category.comp_id, Category.id_comp]
    · change (f ≫ g) ≫ c₁ = 𝟙 P ≫ c₁
      rw [Category.assoc, show g ≫ c₁ = u₁ from hg₁]
      dsimp only [u₁]
      rw [← Category.assoc f, hf₁]
      dsimp only [t]
      rw [Category.assoc, hi₀, Category.comp_id, Category.id_comp]
  · apply pullback.hom_ext
    · change (g ≫ f) ≫ pullback.fst q q = 𝟙 Z ≫ pullback.fst q q
      rw [Category.assoc g, hf₀]
      dsimp only [s]
      rw [← Category.assoc g, show g ≫ c₀ = u₀ from hg₀]
      dsimp only [u₀]
      rw [Category.assoc, hi₁, Category.comp_id, Category.id_comp]
    · change (g ≫ f) ≫ pullback.snd q q = 𝟙 Z ≫ pullback.snd q q
      rw [Category.assoc g, hf₁]
      dsimp only [t]
      rw [← Category.assoc g, show g ≫ c₁ = u₁ from hg₁]
      dsimp only [u₁]
      rw [Category.assoc, hi₁, Category.comp_id, Category.id_comp]

/-- The endpoint pair comparison is the right-fibration boundary
restriction on the actual degree-one relative diagram core. -/
theorem exists_compactCommaDegreeOneEndpointPullback
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌)
    {W : Y _⦋0⦌} (s t : Over.mk (sliceProj W) ⟶ Over.mk (compactArrowCommaCoreBase F))
    (m : sliceOver W ⟶ pullback (compactArrowCommaCoreBase F) (compactArrowCommaCoreBase F))
    (h₀ : m ≫ pullback.fst _ _ = s.left) (h₁ : m ≫ pullback.snd _ _ = t.left)
    (hm : categoricalEquivalences m) :
    let p := compactArrowPointCommaBase Y F
    let hp := isCartesianFibration_compactArrowPointCommaBase hY F
    let i := compactArrowCommaDegreeZeroIso hY F
    let D := originalFixedEndpointFamily hY F W s.left t.left
    ∃ j : D.left ⟶ relativeDiagramCore p Δ[1], categoricalEquivalences j ∧
      j ≫ relativeDiagramCoreRestrict hp (stdSimplex.δ (1 : Fin 2)) ≫ i.hom.left = D.hom ≫ s.left ∧
      j ≫ relativeDiagramCoreRestrict hp (stdSimplex.δ (0 : Fin 2)) ≫ i.hom.left = D.hom ≫ t.left ∧
      j ≫ relativeDiagramCoreBase p Δ[1] = D.hom ≫ sliceProj W := by
  intro p hp i D
  let q := compactArrowCommaCoreBase F
  let I := (Δ[1] : SSet.{u + 1})
  let L := (Δ[0] : SSet.{u + 1}) ⨿ Δ[0]
  let r := relativeDiagramCoreRestrict hp vertexPairInclusion
  obtain ⟨iP, hiP₀, hiP₁⟩ := exists_compactCommaPairCoreIso hY F
  let f : relativeDiagramCore p I ⟶ compactArrowCommaCore F :=
    relativeDiagramCoreRestrict hp (stdSimplex.δ (1 : Fin 2)) ≫ i.hom.left
  let g : relativeDiagramCore p I ⟶ compactArrowCommaCore F :=
    relativeDiagramCoreRestrict hp (stdSimplex.δ (0 : Fin 2)) ≫ i.hom.left
  let u₀ := lift f g
  let s₀ : sliceOver W ⟶ compactArrowCommaCore F := s.left
  let t₀ : sliceOver W ⟶ compactArrowCommaCore F := t.left
  let u₁ := lift s₀ t₀
  let d : relativeDiagramCore p L ⟶ compactArrowCommaCore F ⊗ compactArrowCommaCore F :=
    lift (relativeDiagramCoreRestrict hp coprod.inl ≫ i.hom.left)
      (relativeDiagramCoreRestrict hp coprod.inr ≫ i.hom.left)
  have hrd : r ≫ d = u₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [d, u₀, f, lift_fst, Category.assoc]
      dsimp only [r]
      rw [← Category.assoc, ← relativeDiagramCoreRestrict_comp]
      exact congrArg (fun b ↦ relativeDiagramCoreRestrict hp b ≫ i.hom.left) vertexPairInclusion_inl.{u + 1}
    · simp only [d, u₀, g, lift_snd, Category.assoc]
      dsimp only [r]
      rw [← Category.assoc, ← relativeDiagramCoreRestrict_comp]
      exact congrArg (fun b ↦ relativeDiagramCoreRestrict hp b ≫ i.hom.left) vertexPairInclusion_inr.{u + 1}
  let h := m ≫ iP.inv
  have hr : categoricalEquivalences h :=
    categoricalEquivalences.comp_mem _ _ hm (categoricalEquivalences.of_isIso _)
  have hiD : iP.hom ≫ lift (pullback.fst q q) (pullback.snd q q) = d := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, d]
      exact hiP₀
    · simp only [Category.assoc, lift_snd, d]
      exact hiP₁
  have hd : h ≫ d = u₁ := by
    change (m ≫ iP.inv) ≫ d = _
    rw [← hiD, Category.assoc, Iso.inv_hom_id_assoc]
    apply CartesianMonoidalCategory.hom_ext
    · change m ≫ lift (pullback.fst q q) (pullback.snd q q) ≫
          fst (compactArrowCommaCore F) (compactArrowCommaCore F) =
        lift s₀ t₀ ≫ fst (compactArrowCommaCore F) (compactArrowCommaCore F)
      rw [lift_fst, lift_fst]
      exact h₀
    · change m ≫ lift (pullback.fst q q) (pullback.snd q q) ≫
          snd (compactArrowCommaCore F) (compactArrowCommaCore F) =
        lift s₀ t₀ ≫ snd (compactArrowCommaCore F) (compactArrowCommaCore F)
      rw [lift_snd, lift_snd]
      exact h₁
  let : Mono d := by
    rw [← hiD]
    have hMono : Mono (lift (pullback.fst q q) (pullback.snd q q)) := by
      constructor
      intro Z a b w
      apply pullback.hom_ext (f := q) (g := q)
      · simpa only [Category.assoc, lift_fst] using congrArg
          (· ≫ fst (compactArrowCommaCore F) (compactArrowCommaCore F)) w
      · simpa only [Category.assoc, lift_snd] using congrArg
          (· ≫ snd (compactArrowCommaCore F) (compactArrowCommaCore F)) w
    exact mono_comp _ _
  have hpb₀ := IsPullback.of_hasPullback u₀ u₁
  have hcomm : pullback.fst u₀ u₁ ≫ r = pullback.snd u₀ u₁ ≫ h := by
    apply (cancel_mono d).1
    simpa only [Category.assoc, hrd, hd] using hpb₀.w
  have hpb : IsPullback (pullback.fst u₀ u₁) (pullback.snd u₀ u₁) r h := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hcomm) ?_)
    intro c
    let l := hpb₀.lift c.fst c.snd (by rw [← hrd, ← hd, ← Category.assoc, c.condition, Category.assoc])
    refine ⟨l, hpb₀.lift_fst _ _ _, hpb₀.lift_snd _ _ _, ?_⟩
    intro m hF hS
    apply hpb₀.hom_ext
    · exact hF.trans (hpb₀.lift_fst _ _ _).symm
    · exact hS.trans (hpb₀.lift_snd _ _ _).symm
  have hR := rightFibrations_cartesianCotensorRestriction hp vertexPairInclusion r
    (relativeDiagramCoreRestrict_ι hp vertexPairInclusion)
  have hRC := ((isRightFibration_iff_rightFibrations r).2 hR).isCartesianFibration
  have hs : relativeDiagramCoreBase p I = f ≫ q := by
    have hi : i.hom.left ≫ q = relativeDiagramCoreBase p Δ[0] := i.hom.w
    dsimp only [f]
    rw [Category.assoc, hi, relativeDiagramCoreRestrict_base]
  have w₀ : pullback.fst u₀ u₁ ≫ f = pullback.snd u₀ u₁ ≫ s.left := by
    have h := congrArg (· ≫ fst (compactArrowCommaCore F) (compactArrowCommaCore F)) hpb₀.w
    simpa only [Category.assoc, u₀, u₁, lift_fst] using h
  have w₁ : pullback.fst u₀ u₁ ≫ g = pullback.snd u₀ u₁ ≫ t.left := by
    have h := congrArg (· ≫ snd (compactArrowCommaCore F) (compactArrowCommaCore F)) hpb₀.w
    simpa only [Category.assoc, u₀, u₁, lift_snd] using h
  refine ⟨pullback.fst u₀ u₁, ?_, w₀, w₁, ?_⟩
  · have H := hRC.isCategoricalEquivalence_pullback_fst
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 hr)
    exact hpb.isoPullback_hom_fst ▸ categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso hpb.isoPullback.hom) H.categoricalEquivalences
  · have hS : s.left ≫ q = sliceProj W := s.w
    change pullback.fst u₀ u₁ ≫ relativeDiagramCoreBase p I = pullback.snd u₀ u₁ ≫ sliceProj W
    rw [hs, ← Category.assoc, w₀, Category.assoc, hS]

end Endpoints

end
end HigherToposTheory
