module

public import HigherToposTheory.Chapter1.RealizedHomotopyExtension
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.Topology.Homotopy.Contractible
import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Lifting tests for a realized deformation retract

For the geometric comparison behind [HTT Remark 1.2.10.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61),
the singular images of the terminal and path-endpoint maps test extension
of maps and homotopies on actual realizations. The homotopy test prescribes
both time endpoints and the entire side. Ordinary Kan anodyne extensions
pass these tests and realize to weak homotopy equivalences.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet Simplicial
open scoped Topology unitInterval
open HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory
noncomputable section

/-- Evaluation at both ends of the compact-open path space. -/
def pathEndpoints (Y : TopCat.{u}) : TopCat.of C(I, Y) ⟶ TopCat.of (Y × Y) :=
  TopCat.ofHom ⟨fun p => (p 0, p 1), (continuous_eval_const 0).prodMk (continuous_eval_const 1)⟩

theorem pathEndpoints_apply (Y : TopCat.{u}) (p : C(I, Y)) :
    pathEndpoints Y p = (p 0, p 1) := by
  rfl

/-- The singular images of the terminal maps and the compact-open path endpoint maps. -/
def realizedLiftingTests : MorphismProperty SSet.{u} :=
  MorphismProperty.ofHoms (fun Y : TopCat.{u} => TopCat.toSSet.map (terminal.from Y)) ⊔
    MorphismProperty.ofHoms (fun Y : TopCat.{u} => TopCat.toSSet.map (pathEndpoints Y))

/-- Extension along the actual realization, on maps and on homotopies with both
endpoints already specified on the ambient realization. -/
structure RealizedExtensionProperties {A B : SSet.{u}} (i : A ⟶ B) : Prop where
  maps : ∀ (Y : TopCat.{u}) (a : C(|A|, Y)), ∃ b : C(|B|, Y), ∀ x, b (toTop.map i x) = a x
  homotopies : ∀ (Y : TopCat.{u}) (f₀ f₁ : C(|B|, Y)) (h : C(I × |A|, Y)),
    (∀ a, h (0, a) = f₀ (toTop.map i a)) → (∀ a, h (1, a) = f₁ (toTop.map i a)) →
    ∃ g : C(I × |B|, Y), (∀ b, g (0, b) = f₀ b) ∧ (∀ b, g (1, b) = f₁ b) ∧
      ∀ (t : I) (a : |A|), g (t, toTop.map i a) = h (t, a)

private theorem hasLiftingProperty_terminal_iff {A B Y : TopCat.{u}} (i : A ⟶ B) :
    HasLiftingProperty i (terminal.from Y) ↔ ∀ a : C(A, Y), ∃ b : C(B, Y), ∀ x, b (i x) = a x := by
  constructor
  · intro hi a
    let sq : CommSq (TopCat.ofHom a) i (terminal.from Y) (terminal.from B) :=
      ⟨terminalIsTerminal.hom_ext _ _⟩
    exact ⟨sq.lift.hom, fun x => ConcreteCategory.congr_hom sq.fac_left x⟩
  · intro h
    constructor
    intro f g sq
    obtain ⟨b, hb⟩ := h f.hom
    exact CommSq.HasLift.mk'
      { l := TopCat.ofHom b
        fac_left := by ext x; exact hb x
        fac_right := terminalIsTerminal.hom_ext _ _ }

private theorem hasLiftingProperty_pathEndpoints_iff {A B Y : TopCat.{u}} (i : A ⟶ B) :
    HasLiftingProperty i (pathEndpoints Y) ↔
      ∀ (f₀ f₁ : C(B, Y)) (h : C(I × A, Y)),
        (∀ a, h (0, a) = f₀ (i a)) → (∀ a, h (1, a) = f₁ (i a)) →
        ∃ g : C(I × B, Y), (∀ b, g (0, b) = f₀ b) ∧ (∀ b, g (1, b) = f₁ b) ∧
          ∀ (t : I) (a : A), g (t, i a) = h (t, a) := by
  constructor
  · intro hi f₀ f₁ h h₀ h₁
    let f : A ⟶ TopCat.of C(I, Y) := TopCat.ofHom (h.comp (Homeomorph.prodComm A I)).curry
    let g : B ⟶ TopCat.of (Y × Y) := TopCat.ofHom (f₀.prodMk f₁)
    let sq : CommSq f i (pathEndpoints Y) g := ⟨by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro a
      change (h (0, a), h (1, a)) = (f₀ (i a), f₁ (i a))
      exact Prod.ext (h₀ a) (h₁ a)⟩
    refine ⟨sq.lift.hom.uncurry.comp (Homeomorph.prodComm I B), ?_, ?_, ?_⟩
    · intro b
      exact congrArg Prod.fst (ConcreteCategory.congr_hom sq.fac_right b)
    · intro b
      exact congrArg Prod.snd (ConcreteCategory.congr_hom sq.fac_right b)
    · intro t a
      have hfa := ConcreteCategory.congr_hom sq.fac_left a
      change sq.lift.hom (i a) = (h.comp (Homeomorph.prodComm A I)).curry a at hfa
      exact DFunLike.congr_fun hfa t
  · intro h
    constructor
    intro f g sq
    let hA : C(I × A, Y) := f.hom.uncurry.comp (Homeomorph.prodComm I A)
    let f₀ : C(B, Y) := ContinuousMap.fst.comp g.hom
    let f₁ : C(B, Y) := ContinuousMap.snd.comp g.hom
    obtain ⟨l, hl₀, hl₁, hli⟩ := h f₀ f₁ hA
      (fun a => congrArg Prod.fst (ConcreteCategory.congr_hom sq.w a))
      (fun a => congrArg Prod.snd (ConcreteCategory.congr_hom sq.w a))
    exact CommSq.HasLift.mk'
      { l := TopCat.ofHom (l.comp (Homeomorph.prodComm B I)).curry
        fac_left := by ext a t; exact hli t a
        fac_right := by
          apply TopCat.hom_ext
          apply ContinuousMap.ext
          intro b
          change (l (0, b), l (1, b)) = ((g b).1, (g b).2)
          exact Prod.ext (hl₀ b) (hl₁ b) }

/-- Left lifting against the singular tests is extension of realized maps and
homotopies with both endpoints fixed. -/
theorem realizedLiftingTests_iff {A B : SSet.{u}} (i : A ⟶ B) :
    realizedLiftingTests.llp i ↔ RealizedExtensionProperties i := by
  constructor
  · intro hi
    refine ⟨?_, ?_⟩
    · intro Y
      apply (hasLiftingProperty_terminal_iff (Y := Y) (toTop.map i)).mp
      exact (sSetTopAdj.hasLiftingProperty_iff i (terminal.from Y)).mpr
        (hi _ (Or.inl ⟨Y⟩))
    · intro Y
      apply (hasLiftingProperty_pathEndpoints_iff (Y := Y) (toTop.map i)).mp
      exact (sSetTopAdj.hasLiftingProperty_iff i (pathEndpoints Y)).mpr
        (hi _ (Or.inr ⟨Y⟩))
  · intro hi X Y p hp
    obtain hp | hp := hp
    · obtain ⟨Y⟩ := hp
      exact (sSetTopAdj.hasLiftingProperty_iff i (terminal.from Y)).mp
        ((hasLiftingProperty_terminal_iff (toTop.map i)).mpr (hi.maps Y))
    · obtain ⟨Y⟩ := hp
      exact (sSetTopAdj.hasLiftingProperty_iff i (pathEndpoints Y)).mp
        ((hasLiftingProperty_pathEndpoints_iff (toTop.map i)).mpr (hi.homotopies Y))

/-- A retraction of the actual realization and a deformation fixing its source
at every time. -/
structure RealizedDeformationRetract {A B : SSet.{u}} (i : A ⟶ B) where
  retraction : C(|B|, |A|)
  retraction_apply : ∀ a, retraction (toTop.map i a) = a
  homotopy : C(I × |B|, |B|)
  homotopy_zero : ∀ b, homotopy (0, b) = toTop.map i (retraction b)
  homotopy_one : ∀ b, homotopy (1, b) = b
  homotopy_fixed : ∀ (t : I) (a : |A|), homotopy (t, toTop.map i a) = toTop.map i a

private theorem RealizedExtensionProperties.deformationRetract {A B : SSet.{u}} {i : A ⟶ B}
    (h : RealizedExtensionProperties i) : Nonempty (RealizedDeformationRetract i) := by
  obtain ⟨r, hr⟩ := h.maps |A| (ContinuousMap.id |A|)
  let f := (toTop.map i).hom
  obtain ⟨g, g₀, g₁, gA⟩ := h.homotopies |B| (f.comp r) (ContinuousMap.id |B|)
    (f.comp ContinuousMap.snd) (fun a => (congrArg f (hr a)).symm) (fun _ => rfl)
  exact ⟨⟨r, hr, g, g₀, g₁, gA⟩⟩


private def prismEnd (T : SSet.{u}) (right : Bool) : (Δ[0] : SSet.{u}) ⊗ T ⟶ (∂Δ[1] : SSet.{u}) ⊗ T :=
  boundary.ι (if right then 0 else 1) ▷ T

private theorem prismEnd_whiskerLeft {A B : SSet.{u}} (i : A ⟶ B) (right : Bool) :
    prismEnd A right ≫ ((∂Δ[1] : SSet.{u}) ◁ i) = ((Δ[0] : SSet.{u}) ◁ i) ≫ prismEnd B right := by
  unfold prismEnd
  rw [whisker_exchange]

private theorem prismEnd_ι (T : SSet.{u}) (right : Bool) :
    prismEnd T right ≫ ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ T) =
      RealizedPrism.endpointInclusion right ▷ T := by
  rw [prismEnd, ← comp_whiskerRight, boundary.ι_ι]
  cases right <;> rfl

private theorem boundary_isPushout :
    IsPushout (initial.to (Δ[0] : SSet.{u})) (initial.to (Δ[0] : SSet.{u}))
      (boundary.ι (1 : Fin 2)) (boundary.ι (0 : Fin 2)) := by
  have h : Subcomplex.BicartSq (⊥ : (Δ[1] : SSet.{u}).Subcomplex)
      (stdSimplex.face {1}ᶜ) (stdSimplex.face {0}ᶜ) (boundary 1) := by
    constructor
    · rw [boundary_eq_iSup]
      exact le_antisymm
        (sup_le (le_iSup (fun i : Fin 2 => stdSimplex.face {i}ᶜ) 1)
          (le_iSup (fun i : Fin 2 => stdSimplex.face {i}ᶜ) 0))
        (iSup_le (Fin.forall_fin_two.2 ⟨le_sup_right, le_sup_left⟩))
    · rw [stdSimplex.face_inter_face,
        show ({(1 : Fin 2)}ᶜ ⊓ {(0 : Fin 2)}ᶜ : Finset (Fin 2)) = ∅ from by decide,
        stdSimplex.face_empty]
  apply h.isPushout.of_iso' (initialIsInitial.uniqueUpToIso Subcomplex.isInitialBot)
    (stdSimplex.faceSingletonComplIso 1) (stdSimplex.faceSingletonComplIso 0) (Iso.refl _)
    (initialIsInitial.hom_ext _ _) (initialIsInitial.hom_ext _ _)
  · change (stdSimplex.faceSingletonComplIso (1 : Fin 2)).hom ≫ boundary.faceι 1 = boundary.ι 1 ≫ 𝟙 _
    rw [← boundary.faceSingletonComplIso_inv_ι, Iso.hom_inv_id_assoc, Category.comp_id]
  · change (stdSimplex.faceSingletonComplIso (0 : Fin 2)).hom ≫ boundary.faceι 0 = boundary.ι 0 ≫ 𝟙 _
    rw [← boundary.faceSingletonComplIso_inv_ι, Iso.hom_inv_id_assoc, Category.comp_id]

private theorem realizedEnds_isPushout (T : SSet.{u}) :
    IsPushout ((tensorRight T ⋙ toTop).map (initial.to (Δ[0] : SSet.{u})))
      ((tensorRight T ⋙ toTop).map (initial.to (Δ[0] : SSet.{u})))
      (toTop.map (prismEnd T false)) (toTop.map (prismEnd T true)) :=
  boundary_isPushout.map (tensorRight T ⋙ toTop)

private theorem realizedEnds_hom_ext {T : SSet.{u}} {Y : TopCat.{u}}
    {g k : |(∂Δ[1] : SSet.{u}) ⊗ T| ⟶ Y}
    (h : ∀ (right : Bool) (z : |(Δ[0] : SSet.{u}) ⊗ T|),
      g (toTop.map (prismEnd T right) z) = k (toTop.map (prismEnd T right) z)) : g = k := by
  apply (realizedEnds_isPushout T).hom_ext
  · ext z
    exact h false z
  · ext z
    exact h true z

private theorem realizedEnds_desc (T : SSet.{u}) {Y : TopCat.{u}} (f₀ f₁ : C(|T|, Y)) :
    ∃ g : |(∂Δ[1] : SSet.{u}) ⊗ T| ⟶ Y,
      ∀ (right : Bool) (z : |(Δ[0] : SSet.{u}) ⊗ T|),
        g (toTop.map (prismEnd T right) z) =
          (if right then f₁ else f₀) (toTop.map (snd (Δ[0] : SSet.{u}) T) z) := by
  let F := tensorRight T ⋙ toTop
  let f (p : C(|T|, Y)) : |(Δ[0] : SSet.{u}) ⊗ T| ⟶ Y :=
    TopCat.ofHom (p.comp (toTop.map (snd (Δ[0] : SSet.{u}) T)).hom)
  have h0 : IsInitial (F.obj (⊥_ SSet.{u})) := isColimitOfHasInitialOfPreservesColimit F
  let q := realizedEnds_isPushout T
  have h : F.map (initial.to (Δ[0] : SSet.{u})) ≫ f f₀ = F.map (initial.to (Δ[0] : SSet.{u})) ≫ f f₁ :=
    h0.hom_ext _ _
  refine ⟨q.desc (f f₀) (f f₁) h, ?_⟩
  intro right z
  cases right
  · exact ConcreteCategory.congr_hom (q.inl_desc (f f₀) (f f₁) h) z
  · exact ConcreteCategory.congr_hom (q.inr_desc (f f₀) (f f₁) h) z


private abbrev prismBoundary {B : SSet.{u}} (A : B.Subcomplex) :=
  Subcomplex.unionProd (boundary 1) A

private noncomputable abbrev prismSide {B : SSet.{u}} (A : B.Subcomplex) :=
  Subcomplex.unionProd.ι₁ (boundary 1) A

private noncomputable abbrev prismEnds {B : SSet.{u}} (A : B.Subcomplex) :=
  Subcomplex.unionProd.ι₂ (boundary 1) A

private theorem prismBoundary_side {B : SSet.{u}} (A : B.Subcomplex)
    (z : |(Δ[1] : SSet.{u}) ⊗ (A : SSet.{u})|) :
    toTop.map (prismBoundary A).ι (toTop.map (prismSide A) z) =
      toTop.map ((Δ[1] : SSet.{u}) ◁ A.ι) z := by
  rw [← toTop.map_comp_apply, Subcomplex.unionProd.ι₁_ι]

private theorem prismBoundary_end {B : SSet.{u}} (A : B.Subcomplex)
    (right : Bool) (z : |(Δ[0] : SSet.{u}) ⊗ B|) :
    toTop.map (prismBoundary A).ι
        (toTop.map (prismEnds A) (toTop.map (prismEnd B right) z)) =
      toTop.map (RealizedPrism.endpointInclusion right ▷ B) z := by
  rw [← toTop.map_comp_apply, Subcomplex.unionProd.ι₂_ι, ← toTop.map_comp_apply, prismEnd_ι]

private theorem realizedPrismBoundary_hom_ext {B : SSet.{u}} (A : B.Subcomplex) {Y : TopCat.{u}}
    {f g : |(prismBoundary A : SSet.{u})| ⟶ Y}
    (hs : ∀ z : |(Δ[1] : SSet.{u}) ⊗ (A : SSet.{u})|,
      f (toTop.map (prismSide A) z) = g (toTop.map (prismSide A) z))
    (he : ∀ (right : Bool) (z : |(Δ[0] : SSet.{u}) ⊗ B|),
      f (toTop.map (prismEnds A) (toTop.map (prismEnd B right) z)) =
      g (toTop.map (prismEnds A) (toTop.map (prismEnd B right) z))) : f = g := by
  apply ((Subcomplex.unionProd.isPushout (boundary 1) A).map toTop).hom_ext
  · ext z
    exact hs z
  · apply realizedEnds_hom_ext
    exact he

private theorem realizedPrismBoundary_desc {B : SSet.{u}} (A : B.Subcomplex) {Y : TopCat.{u}}
    (f₀ f₁ : C(|B|, Y)) (h : C(I × |(A : SSet.{u})|, Y))
    (h₀ : ∀ a, h (0, a) = f₀ (toTop.map A.ι a)) (h₁ : ∀ a, h (1, a) = f₁ (toTop.map A.ι a)) :
    ∃ g : |(prismBoundary A : SSet.{u})| ⟶ Y,
      (∀ z, g (toTop.map (prismSide A) z) = h (RealizedPrism.homeo A z)) ∧
      ∀ (right : Bool) (z : |(Δ[0] : SSet.{u}) ⊗ B|),
        g (toTop.map (prismEnds A) (toTop.map (prismEnd B right) z)) =
          (if right then f₁ else f₀) (toTop.map (snd (Δ[0] : SSet.{u}) B) z) := by
  obtain ⟨ends, hends⟩ := realizedEnds_desc B f₀ f₁
  let side : |(Δ[1] : SSet.{u}) ⊗ (A : SSet.{u})| ⟶ Y := TopCat.ofHom (h.comp (RealizedPrism.homeo A))
  have hm : toTop.map ((boundary 1).ι ▷ (A : SSet.{u})) ≫ side =
      toTop.map ((∂Δ[1] : SSet.{u}) ◁ A.ι) ≫ ends := by
    apply realizedEnds_hom_ext
    intro right z
    change h (RealizedPrism.homeo A (toTop.map ((boundary 1).ι ▷ (A : SSet.{u}))
      (toTop.map (prismEnd A right) z))) =
        ends (toTop.map ((∂Δ[1] : SSet.{u}) ◁ A.ι) (toTop.map (prismEnd A right) z))
    have hleft : RealizedPrism.homeo A (toTop.map ((boundary 1).ι ▷ (A : SSet.{u}))
        (toTop.map (prismEnd A right) z)) =
          (RealizedPrism.endpoint right, toTop.map (snd (Δ[0] : SSet.{u}) A) z) := by
      rw [← toTop.map_comp_apply, prismEnd_ι, RealizedPrism.homeo_endpointInclusion_whiskerRight]
    rw [hleft, ← toTop.map_comp_apply, prismEnd_whiskerLeft, toTop.map_comp_apply, hends,
      ← toTop.map_comp_apply, whiskerLeft_snd, toTop.map_comp_apply]
    cases right
    · exact h₀ _
    · exact h₁ _
  let Q := (Subcomplex.unionProd.isPushout (boundary 1) A).map toTop
  refine ⟨Q.desc side ends hm, ?_, ?_⟩
  · intro z
    exact ConcreteCategory.congr_hom (Q.inl_desc side ends hm) z
  · intro right z
    exact (ConcreteCategory.congr_hom (Q.inr_desc side ends hm) _).trans (hends right z)


private theorem RealizedDeformationRetract.extensionPropertiesForSubcomplex {B : SSet.{u}} (A : B.Subcomplex)
    (r : RealizedDeformationRetract A.ι) : RealizedExtensionProperties A.ι := by
  constructor
  · intro Y a
    exact ⟨a.comp r.retraction, fun x => congrArg a (r.retraction_apply x)⟩
  · intro Y f₀ f₁ h h₀ h₁
    let f (a : C(|B|, Y)) : C(|B|, C(I, Y)) :=
      ((a.comp r.homotopy).comp (Homeomorph.prodComm |B| I)).curry
    let side : C(I × |(A : SSet.{u})|, C(I, Y)) := (ContinuousMap.const' (X := I)).comp h
    have ha₀ (a : |(A : SSet.{u})|) : side (0, a) = f f₀ (toTop.map A.ι a) := by
      ext s
      change h (0, a) = f₀ (r.homotopy (s, toTop.map A.ι a))
      rw [r.homotopy_fixed, h₀]
    have ha₁ (a : |(A : SSet.{u})|) : side (1, a) = f f₁ (toTop.map A.ι a) := by
      ext s
      change h (1, a) = f₁ (r.homotopy (s, toTop.map A.ι a))
      rw [r.homotopy_fixed, h₁]
    obtain ⟨p, hpSide, hpEnds⟩ := realizedPrismBoundary_desc A (Y := TopCat.of C(I, Y)) (f f₀) (f f₁) side ha₀ ha₁
    let hP : C(I × |(prismBoundary A : SSet.{u})|, Y) :=
      p.hom.uncurry.comp (Homeomorph.prodComm I |(prismBoundary A : SSet.{u})|)
    let start : C(|(Δ[1] : SSet.{u}) ⊗ B|, Y) :=
      h.comp (((ContinuousMap.id I).prodMap r.retraction).comp (RealizedPrism.homeo B))
    have hstart : TopCat.ofHom (hP.curry 0) = toTop.map (prismBoundary A).ι ≫ TopCat.ofHom start := by
      apply realizedPrismBoundary_hom_ext A
      · intro z
        change (p (toTop.map (prismSide A) z)) 0 =
          start (toTop.map (prismBoundary A).ι (toTop.map (prismSide A) z))
        rw [hpSide, prismBoundary_side]
        change h (RealizedPrism.homeo A z) = h
          ((RealizedPrism.homeo B (toTop.map (Δ[1] ◁ A.ι) z)).1,
            r.retraction (RealizedPrism.homeo B (toTop.map (Δ[1] ◁ A.ι) z)).2)
        rw [← id_tensorHom, RealizedPrism.homeo_naturality, r.retraction_apply]
      · intro right z
        change (p (toTop.map (prismEnds A) (toTop.map (prismEnd B right) z))) 0 =
          start (toTop.map (prismBoundary A).ι
            (toTop.map (prismEnds A) (toTop.map (prismEnd B right) z)))
        rw [hpEnds, prismBoundary_end]
        change ((if right then f f₁ else f f₀) (toTop.map (snd Δ[0] B) z)) 0 =
          h ((RealizedPrism.homeo B (toTop.map (RealizedPrism.endpointInclusion right ▷ B) z)).1,
            r.retraction (RealizedPrism.homeo B (toTop.map (RealizedPrism.endpointInclusion right ▷ B) z)).2)
        rw [RealizedPrism.homeo_endpointInclusion_whiskerRight]
        cases right
        · change f₀ (r.homotopy (0, toTop.map (snd Δ[0] B) z)) =
            h (0, r.retraction (toTop.map (snd Δ[0] B) z))
          rw [r.homotopy_zero, h₀]
        · change f₁ (r.homotopy (0, toTop.map (snd Δ[0] B) z)) =
            h (1, r.retraction (toTop.map (snd Δ[0] B) z))
          rw [r.homotopy_zero, h₁]
    obtain ⟨G, _, hG⟩ := realized_mono_hep (prismBoundary A).ι Y start hP
      (fun z => ConcreteCategory.congr_hom hstart z)
    let g : C(I × |B|, Y) := (G.curry 1).comp (RealizedPrism.homeo B).symm
    have gEnd (right : Bool) (z : |(Δ[0] : SSet.{u}) ⊗ B|) :
        g (RealizedPrism.endpoint right, toTop.map (snd Δ[0] B) z) =
          (if right then f₁ else f₀) (toTop.map (snd Δ[0] B) z) := by
      rw [← RealizedPrism.homeo_endpointInclusion_whiskerRight right z]
      change G (1, (RealizedPrism.homeo B).symm (RealizedPrism.homeo B (toTop.map
        (RealizedPrism.endpointInclusion right ▷ B) z))) = _
      rw [Homeomorph.symm_apply_apply, ← prismBoundary_end A right z, hG]
      change (p (toTop.map (prismEnds A) (toTop.map (prismEnd B right) z))) 1 = _
      rw [hpEnds]
      cases right
      · exact congrArg f₀ (r.homotopy_one _)
      · exact congrArg f₁ (r.homotopy_one _)
    refine ⟨g, ?_, ?_, ?_⟩
    · intro b
      obtain ⟨z, hz⟩ := (bijective_prodComparison_toTop (Δ[0] : SSet.{u}) B).surjective (default, b)
      have hz' : toTop.map (snd Δ[0] B) z = b := congrArg Prod.snd hz
      simpa only [RealizedPrism.endpoint, Bool.false_eq_true, ↓reduceIte, hz'] using gEnd false z
    · intro b
      obtain ⟨z, hz⟩ := (bijective_prodComparison_toTop (Δ[0] : SSet.{u}) B).surjective (default, b)
      have hz' : toTop.map (snd Δ[0] B) z = b := congrArg Prod.snd hz
      simpa only [RealizedPrism.endpoint, ite_true, hz'] using gEnd true z
    · intro t a
      let z := (RealizedPrism.homeo A).symm (t, a)
      have hz : RealizedPrism.homeo A z = (t, a) := Homeomorph.apply_symm_apply _ _
      have hz' : RealizedPrism.homeo B (toTop.map (prismBoundary A).ι
          (toTop.map (prismSide A) z)) = (t, toTop.map A.ι a) := by
        rw [prismBoundary_side, ← id_tensorHom, RealizedPrism.homeo_naturality, hz]
      change G (1, (RealizedPrism.homeo B).symm (t, toTop.map A.ι a)) = h (t, a)
      rw [← hz', Homeomorph.symm_apply_apply, hG]
      change (p (toTop.map (prismSide A) z)) 1 = h (t, a)
      rw [hpSide, hz]
      rfl

private theorem RealizedDeformationRetract.extensionProperties {A B : SSet.{u}} {i : A ⟶ B}
    [Mono i] (r : RealizedDeformationRetract i) : RealizedExtensionProperties i := by
  let T := Subcomplex.range i
  let e := asIso (Subcomplex.toRange i)
  let eTop := TopCat.homeoOfIso (toTop.mapIso e)
  have he (a : |A|) : toTop.map T.ι (eTop a) = toTop.map i a := by
    change (toTop.map (Subcomplex.toRange i) ≫ toTop.map T.ι) a = _
    rw [← Functor.map_comp, Subcomplex.toRange_ι]
  let rT : RealizedDeformationRetract T.ι :=
    { retraction := (eTop : C(|A|, |(T : SSet.{u})|)).comp r.retraction
      retraction_apply := by
        intro z
        obtain ⟨a, rfl⟩ := eTop.surjective z
        change eTop (r.retraction (toTop.map T.ι (eTop a))) = eTop a
        rw [he, r.retraction_apply]
      homotopy := r.homotopy
      homotopy_zero := fun z => (r.homotopy_zero z).trans (he _).symm
      homotopy_one := r.homotopy_one
      homotopy_fixed := by
        intro t z
        obtain ⟨a, rfl⟩ := eTop.surjective z
        rw [he, r.homotopy_fixed] }
  have hT := rT.extensionPropertiesForSubcomplex T
  constructor
  · intro Y a
    obtain ⟨b, hb⟩ := hT.maps Y (a.comp eTop.symm)
    refine ⟨b, fun x => ?_⟩
    rw [← he, hb]
    change a (eTop.symm (eTop x)) = _
    rw [Homeomorph.symm_apply_apply]
  · intro Y f₀ f₁ h h₀ h₁
    let hT' : C(I × |(T : SSet.{u})|, Y) := h.comp ((Homeomorph.refl I).prodCongr eTop.symm)
    have he' (z : |(T : SSet.{u})|) : toTop.map i (eTop.symm z) = toTop.map T.ι z := by
      rw [← he, Homeomorph.apply_symm_apply]
    have hT₀ (a : |(T : SSet.{u})|) : hT' (0, a) = f₀ (toTop.map T.ι a) := by
      change h (0, eTop.symm a) = _
      rw [h₀, he']
    have hT₁ (a : |(T : SSet.{u})|) : hT' (1, a) = f₁ (toTop.map T.ι a) := by
      change h (1, eTop.symm a) = _
      rw [h₁, he']
    obtain ⟨g, hg₀, hg₁, hgA⟩ := hT.homotopies Y f₀ f₁ hT' hT₀ hT₁
    refine ⟨g, hg₀, hg₁, fun t a => ?_⟩
    rw [← he, hgA]
    change h (t, eTop.symm (eTop a)) = _
    rw [Homeomorph.symm_apply_apply]

/-- A realized simplicial monomorphism passes both lifting tests exactly when
it admits a strong deformation retraction along its actual inclusion. -/
theorem realizedLiftingTests_iff_deformationRetract {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    realizedLiftingTests.llp i ↔ Nonempty (RealizedDeformationRetract i) := by
  rw [realizedLiftingTests_iff]
  exact ⟨RealizedExtensionProperties.deformationRetract, fun ⟨r⟩ => r.extensionProperties⟩

private theorem realizedPrism_extensionEquations {B : SSet.{u}} (A : B.Subcomplex)
    {Y : TopCat.{u}} (f₀ f₁ : C(|B|, Y)) (h : C(I × |(A : SSet.{u})|, Y))
    (p : |(prismBoundary A : SSet.{u})| ⟶ Y)
    (hpSide : ∀ z, p (toTop.map (prismSide A) z) = h (RealizedPrism.homeo A z))
    (hpEnds : ∀ (right : Bool) (z : |(Δ[0] : SSet.{u}) ⊗ B|),
      p (toTop.map (prismEnds A) (toTop.map (prismEnd B right) z)) =
        (if right then f₁ else f₀) (toTop.map (snd (Δ[0] : SSet.{u}) B) z))
    (F : C(|(Δ[1] : SSet.{u}) ⊗ B|, Y)) (hF : ∀ x, F (toTop.map (prismBoundary A).ι x) = p x) :
    let g := F.comp (RealizedPrism.homeo B).symm
    (∀ b, g (0, b) = f₀ b) ∧ (∀ b, g (1, b) = f₁ b) ∧
      ∀ (t : I) (a : |(A : SSet.{u})|), g (t, toTop.map A.ι a) = h (t, a) := by
  dsimp only
  have gEnd (right : Bool) (z : |(Δ[0] : SSet.{u}) ⊗ B|) :
      (F.comp (RealizedPrism.homeo B).symm) (RealizedPrism.endpoint right, toTop.map (snd Δ[0] B) z) =
        (if right then f₁ else f₀) (toTop.map (snd Δ[0] B) z) := by
    rw [← RealizedPrism.homeo_endpointInclusion_whiskerRight right z]
    change F ((RealizedPrism.homeo B).symm (RealizedPrism.homeo B (toTop.map
      (RealizedPrism.endpointInclusion right ▷ B) z))) = _
    rw [Homeomorph.symm_apply_apply, ← prismBoundary_end A right z, hF]
    exact hpEnds right z
  refine ⟨?_, ?_, ?_⟩
  · intro b
    obtain ⟨z, hz⟩ := (bijective_prodComparison_toTop (Δ[0] : SSet.{u}) B).surjective (default, b)
    have hz' : toTop.map (snd Δ[0] B) z = b := congrArg Prod.snd hz
    simpa only [RealizedPrism.endpoint, Bool.false_eq_true, ↓reduceIte, hz'] using gEnd false z
  · intro b
    obtain ⟨z, hz⟩ := (bijective_prodComparison_toTop (Δ[0] : SSet.{u}) B).surjective (default, b)
    have hz' : toTop.map (snd Δ[0] B) z = b := congrArg Prod.snd hz
    simpa only [RealizedPrism.endpoint, ite_true, hz'] using gEnd true z
  · intro t a
    let z := (RealizedPrism.homeo A).symm (t, a)
    have hz : RealizedPrism.homeo A z = (t, a) := Homeomorph.apply_symm_apply _ _
    have hz' : RealizedPrism.homeo B (toTop.map (prismBoundary A).ι
        (toTop.map (prismSide A) z)) = (t, toTop.map A.ι a) := by
      rw [prismBoundary_side, ← id_tensorHom, RealizedPrism.homeo_naturality, hz]
    change F ((RealizedPrism.homeo B).symm (t, toTop.map A.ι a)) = h (t, a)
    rw [← hz', Homeomorph.symm_apply_apply, hF]
    rw [hpSide, hz]

private theorem extendRealizedPrism {B : SSet.{u}} (A : B.Subcomplex) (Y : TopCat.{u})
    (extend : ∀ a : C(|(prismBoundary A : SSet.{u})|, Y),
      ∃ b : C(|(Δ[1] : SSet.{u}) ⊗ B|, Y), ∀ x, b (toTop.map (prismBoundary A).ι x) = a x)
    (f₀ f₁ : C(|B|, Y))
    (h : C(I × |(A : SSet.{u})|, Y))
    (h₀ : ∀ a, h (0, a) = f₀ (toTop.map A.ι a)) (h₁ : ∀ a, h (1, a) = f₁ (toTop.map A.ι a)) :
    ∃ g : C(I × |B|, Y), (∀ b, g (0, b) = f₀ b) ∧ (∀ b, g (1, b) = f₁ b) ∧
      ∀ (t : I) (a : |(A : SSet.{u})|), g (t, toTop.map A.ι a) = h (t, a) := by
  obtain ⟨p, hpSide, hpEnds⟩ := realizedPrismBoundary_desc A f₀ f₁ h h₀ h₁
  obtain ⟨F, hF⟩ := extend p.hom
  exact ⟨_, realizedPrism_extensionEquations A f₀ f₁ h p hpSide hpEnds F hF⟩

/-- Lift a continuous homotopy on a realized prism, fixing the entire side
and both ends. The hypothesis is the lift against the actual realized union
of these three pieces. -/
theorem liftRealizedPrism {B : SSet.{u}} (A : B.Subcomplex)
    {X Y : TopCat.{u}} (q : X ⟶ Y)
    [HasLiftingProperty (toTop.map (Subcomplex.unionProd (boundary 1) A).ι) q]
    (f₀ f₁ : C(|B|, X)) (h : C(I × |(A : SSet.{u})|, X)) (H : C(I × |B|, Y))
    (h₀ : ∀ a, h (0, a) = f₀ (toTop.map A.ι a))
    (h₁ : ∀ a, h (1, a) = f₁ (toTop.map A.ι a))
    (H₀ : ∀ b, H (0, b) = q (f₀ b)) (H₁ : ∀ b, H (1, b) = q (f₁ b))
    (hSide : ∀ (t : I) (a : |(A : SSet.{u})|), H (t, toTop.map A.ι a) = q (h (t, a))) :
    ∃ G : C(I × |B|, X), (∀ b, G (0, b) = f₀ b) ∧ (∀ b, G (1, b) = f₁ b) ∧
      (∀ (t : I) (a : |(A : SSet.{u})|), G (t, toTop.map A.ι a) = h (t, a)) ∧
      ∀ z, q (G z) = H z := by
  obtain ⟨p, hpSide, hpEnds⟩ := realizedPrismBoundary_desc A f₀ f₁ h h₀ h₁
  let k : |(Δ[1] : SSet.{u}) ⊗ B| ⟶ Y := TopCat.ofHom (H.comp (RealizedPrism.homeo B))
  let sq : CommSq p (toTop.map (prismBoundary A).ι) q k := ⟨by
    apply realizedPrismBoundary_hom_ext A
    · intro z
      change q (p (toTop.map (prismSide A) z)) =
        H (RealizedPrism.homeo B
          (toTop.map (prismBoundary A).ι (toTop.map (prismSide A) z)))
      rw [hpSide, prismBoundary_side, ← id_tensorHom, RealizedPrism.homeo_naturality]
      exact (hSide _ _).symm
    · intro right z
      change q (p (toTop.map (prismEnds A) (toTop.map (prismEnd B right) z))) =
        H (RealizedPrism.homeo B
          (toTop.map (prismBoundary A).ι (toTop.map (prismEnds A) (toTop.map (prismEnd B right) z))))
      rw [hpEnds, prismBoundary_end, RealizedPrism.homeo_endpointInclusion_whiskerRight]
      cases right
      · exact (H₀ _).symm
      · exact (H₁ _).symm⟩
  obtain ⟨g₀, g₁, gSide⟩ := realizedPrism_extensionEquations A f₀ f₁ h p hpSide hpEnds
    sq.lift.hom (fun x ↦ ConcreteCategory.congr_hom sq.fac_left x)
  refine ⟨_, g₀, g₁, gSide, fun z ↦ ?_⟩
  have hz := ConcreteCategory.congr_hom sq.fac_right ((RealizedPrism.homeo B).symm z)
  change q (sq.lift ((RealizedPrism.homeo B).symm z)) =
    H (RealizedPrism.homeo B ((RealizedPrism.homeo B).symm z)) at hz
  rw [Homeomorph.apply_symm_apply] at hz
  exact hz

private theorem subcomplex_llp_of_contractible {B : SSet.{u}} (A : B.Subcomplex)
    [ContractibleSpace |(A : SSet.{u})|] [ContractibleSpace |B|] :
    realizedLiftingTests.llp A.ι := by
  obtain ⟨r, hr⟩ := extend_into_contractible A.ι |(A : SSet.{u})|
    (id_nullhomotopic _) (ContinuousMap.id _)
  let i := (toTop.map A.ι).hom
  obtain ⟨g, h₀, h₁, hA⟩ := extendRealizedPrism A |B|
    (extend_into_contractible (prismBoundary A).ι |B| (id_nullhomotopic |B|))
    (i.comp r) (ContinuousMap.id |B|) (i.comp ContinuousMap.snd)
    (fun a => (congrArg i (hr a)).symm) (fun _ => rfl)
  exact (realizedLiftingTests_iff_deformationRetract A.ι).mpr ⟨⟨r, hr, g, h₀, h₁, hA⟩⟩

/-- A simplicial mono with contractible domain and codomain realizations passes
the two realized lifting tests. -/
theorem realizedLiftingTests_llp_of_contractible {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    [ContractibleSpace |A|] [ContractibleSpace |B|] : realizedLiftingTests.llp i := by
  let T := Subcomplex.range i
  let e := TopCat.homeoOfIso (toTop.mapIso (asIso (Subcomplex.toRange i)))
  let : ContractibleSpace |(T : SSet.{u})| := e.symm.contractibleSpace
  rw [← Subcomplex.toRange_ι i]
  exact MorphismProperty.comp_mem realizedLiftingTests.llp _ _
    (realizedLiftingTests.llp_of_isIso (Subcomplex.toRange i)) (subcomplex_llp_of_contractible T)

private theorem extendRealized_of_anodyne {A B : SSet.{u}} {i : A ⟶ B}
    (hi : anodyneExtensions i) (Y : TopCat.{u}) (a : C(|A|, Y)) :
    ∃ b : C(|B|, Y), ∀ x, b (toTop.map i x) = a x := by
  have := singularSet_kanComplex Y
  let p := terminal.from (TopCat.toSSet.obj Y)
  have hp : Fibration p := by unfold p; infer_instance
  have : HasLiftingProperty i p := hi p ((HomotopicalAlgebra.fibration_iff p).mp hp)
  let adjoint := sSetTopAdj.homEquiv A Y (TopCat.ofHom a)
  let sq : CommSq adjoint i p (terminal.from B) := ⟨terminalIsTerminal.hom_ext _ _⟩
  let b := (sSetTopAdj.homEquiv B Y).symm sq.lift
  have hb : toTop.map i ≫ b = TopCat.ofHom a := by
    apply (sSetTopAdj.homEquiv A Y).injective
    rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
    exact sq.fac_left
  exact ⟨b.hom, fun x => ConcreteCategory.congr_hom hb x⟩

/-- An ordinary Kan anodyne extension realizes to a strong deformation retract
of its actual codomain onto its actual domain. -/
theorem realizedDeformationRetract_of_anodyneExtensions {A B : SSet.{u}} {i : A ⟶ B}
    (hi : anodyneExtensions i) : Nonempty (RealizedDeformationRetract i) := by
  have hMono : anodyneExtensions.{u} ≤ MorphismProperty.monomorphisms SSet.{u} := by
    rw [anodyneExtensions_eq_retracts_transfiniteCompositions, MorphismProperty.retracts_le_iff,
      MorphismProperty.transfiniteCompositions_le_iff, MorphismProperty.pushouts_le_iff,
      MorphismProperty.coproducts_le_iff]
    exact J_le_monomorphisms
  let : Mono i := hMono _ hi
  let T := Subcomplex.range i
  let e : Arrow.mk i ≅ Arrow.mk T.ι :=
    Arrow.isoMk (asIso (Subcomplex.toRange i)) (Iso.refl B) (by simp [T])
  have hT := (anodyneExtensions.arrow_mk_iso_iff e).mp hi
  have hBoundary : anodyneExtensions (prismBoundary T).ι :=
    anodyneExtensions_unionProd_ι (boundary 1) T hT
  refine (realizedLiftingTests_iff_deformationRetract i).mp
    ((realizedLiftingTests.llp.arrow_mk_iso_iff e).mpr ((realizedLiftingTests_iff T.ι).mpr ?_))
  exact ⟨extendRealized_of_anodyne hT, fun Y => extendRealizedPrism T Y
    (extendRealized_of_anodyne hBoundary Y)⟩

/-- The singular image of the compact-open path endpoint map is a Kan fibration. -/
theorem fibration_singular_pathEndpoints (Y : TopCat.{u}) :
    Fibration (TopCat.toSSet.map (pathEndpoints Y)) := by
  apply (modelCategoryQuillen.fibration_iff _).2
  intro A B i hi
  let : Mono i := J_le_monomorphisms _ hi
  have h : realizedLiftingTests.llp i :=
    (realizedLiftingTests_iff_deformationRetract i).2
      (realizedDeformationRetract_of_anodyneExtensions (MorphismProperty.le_llp_rlp _ _ hi))
  exact h _ (Or.inr ⟨Y⟩)

/-- A realized strong deformation retract induces bijections on components and
on the actual based homotopy groups at every source point. -/
theorem RealizedDeformationRetract.isWeakHomotopyEquivalence {A B : SSet.{u}} {i : A ⟶ B}
    (r : RealizedDeformationRetract i) : IsWeakHomotopyEquivalence (toTop.map i).hom := by
  let f := (toTop.map i).hom
  have hRet : r.retraction.comp f = ContinuousMap.id |A| :=
    ContinuousMap.ext r.retraction_apply
  apply isWeakHomotopyEquivalence_of_homotopyInverse f r.retraction
  · rw [hRet]
    exact ContinuousMap.Homotopy.refl _
  · exact ⟨r.homotopy, r.homotopy_zero, r.homotopy_one⟩

/-- Ordinary Kan anodyne extensions are geometric weak equivalences. -/
theorem simplicialGeometricWeakEquivalences_of_anodyneExtensions {A B : SSet.{u}} {i : A ⟶ B}
    (hi : anodyneExtensions i) : simplicialGeometricWeakEquivalences i := by
  obtain ⟨r⟩ := realizedDeformationRetract_of_anodyneExtensions hi
  exact r.isWeakHomotopyEquivalence

end
end HigherToposTheory
