module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherToposTheory.Chapter2.CartesianFiberwiseEquivalence
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter3.MarkedFinalFiberExtension
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.Cofinality
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.CoherentRelativeRetraction
import all LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension
import LeanFormalizations.Quasicategories.SimplicialDependentProduct
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# The Cartesian correspondence of a functor

HTT Proposition 5.2.1.3 (April 9, 2017, printed pp. 336–338,
[PDF pp. 354–356](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=354)).

The total space is constructed by a dependent product along the final
endpoint of the interval. A probe is a diagram in the source category
together with a lift to the target category on its final-color subcomplex.

To compare two associated correspondences, first replace them by trivial
Kan fibrations so that the specified endpoint inclusions form a monomorphism.
A marked contraction towards the initial color supplies the source coordinate
of a comparison to the dependent product. A coherent homotopy arranges
agreement with the target coordinate on the final-color subcomplex. The
strict-fiber criterion identifies the resulting comparison as a categorical
equivalence. A pullback of trivial Kan fibrations then produces the common
correspondence with both endpoint diagrams prescribed.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (boundaryEndpointSimplex boundaryOneFamily
  boundaryOneFamily_app_endpoint boundaryOne_is_endpoint simplicialSlicePullback_isLeftAdjoint)
open scoped Simplicial

universe u

namespace HigherToposTheory.CartesianIntervalCorrespondence

noncomputable section

local notation "I" => (Δ[1] : SSet)
abbrev final : (I : SSet.{u}).Subcomplex := stdSimplex.face {1}
private abbrev Final := (final : SSet.{u})

private def finalTerminal : IsTerminal (Final : SSet.{u}) :=
  stdSimplex.isTerminalObj₀.ofIso (stdSimplex.faceSingletonIso (1 : Fin 2))

private abbrev localObject (X : SSet.{u}) : Over Final := Over.mk (finalTerminal.from X)

private def localMap {X Y : SSet.{u}} (g : X ⟶ Y) : localObject X ⟶ localObject Y :=
  Over.homMk g (finalTerminal.hom_ext _ _)

abbrev colored (A : Over (I : SSet.{u})) : A.left.Subcomplex := final.preimage A.hom

private abbrev finalPullback : Over (I : SSet.{u}) ⥤ Over (Final : SSet.{u}) :=
  Over.pullback final.ι
private instance : (finalPullback.{u}).IsLeftAdjoint :=
  simplicialSlicePullback_isLeftAdjoint final.ι
private abbrev finalPushforward := (finalPullback.{u}).rightAdjoint
private abbrev finalAdj : finalPullback.{u} ⊣ finalPushforward.{u} :=
  Adjunction.ofIsLeftAdjoint _

private def finalHom (A : Over (I : SSet.{u})) (X : SSet.{u}) :
    (A ⟶ finalPushforward.obj (localObject X)) ≃ ((colored A : SSet.{u}) ⟶ X) :=
  (finalAdj.homEquiv A (localObject X)).symm.trans
    { toFun := fun a ↦ (final.preimageIsoPullback A.hom).hom ≫ a.left
      invFun := fun a ↦ Over.homMk ((final.preimageIsoPullback A.hom).inv ≫ a)
        (finalTerminal.hom_ext _ _)
      left_inv := by intro a; apply Over.OverMorphism.ext; simp
      right_inv := by intro a; simp }

def coloredMap {A B : Over (I : SSet.{u})} (a : A ⟶ B) :
    (colored A : SSet.{u}) ⟶ (colored B : SSet.{u}) :=
  SSet.Subcomplex.lift ((colored A).ι ≫ a.left) (by
    rw [← SSet.Subcomplex.image_eq_range, SSet.Subcomplex.image_le_iff,
      ← SSet.Subcomplex.preimage_comp, Over.w])

@[reassoc]
theorem coloredMap_ι {A B : Over (I : SSet.{u})} (a : A ⟶ B) :
    coloredMap a ≫ (colored B).ι = (colored A).ι ≫ a.left :=
  SSet.Subcomplex.lift_ι _ _

private theorem coloredMap_comparison {A B : Over (I : SSet.{u})} (a : A ⟶ B) :
    coloredMap a ≫ (final.preimageIsoPullback B.hom).hom =
      (final.preimageIsoPullback A.hom).hom ≫ (finalPullback.map a).left := by
  apply pullback.hom_ext
  · rw [Category.assoc, SSet.Subcomplex.preimageIsoPullback_hom_fst, coloredMap_ι,
      Category.assoc]
    change _ = _ ≫ pullback.lift (pullback.fst A.hom final.ι ≫ a.left)
      (pullback.snd A.hom final.ι) _ ≫ pullback.fst B.hom final.ι
    rw [pullback.lift_fst,
      SSet.Subcomplex.preimageIsoPullback_hom_fst_assoc]
  · apply finalTerminal.hom_ext

private theorem finalHom_precomp {A B : Over (I : SSet.{u})} (a : A ⟶ B)
    {X : SSet.{u}} (b : B ⟶ finalPushforward.obj (localObject X)) :
    finalHom A X (a ≫ b) = coloredMap a ≫ finalHom B X b := by
  dsimp only [finalHom, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [finalAdj.homEquiv_naturality_left_symm, Over.comp_left, ← Category.assoc,
    ← coloredMap_comparison, Category.assoc]

private theorem finalHom_postcomp (A : Over (I : SSet.{u})) {X Y : SSet.{u}} (g : X ⟶ Y)
    (b : A ⟶ finalPushforward.obj (localObject X)) :
    finalHom A Y (b ≫ finalPushforward.map (localMap g)) = finalHom A X b ≫ g := by
  dsimp only [finalHom, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [finalAdj.homEquiv_naturality_right_symm, Over.comp_left, Category.assoc]
  rfl

private abbrev constantOver (X : SSet.{u}) : Over (I : SSet.{u}) := Over.mk (snd X I)

private def firstHom (A : Over (I : SSet.{u})) (X : SSet.{u}) :
    (A ⟶ constantOver X) ≃ (A.left ⟶ X) where
  toFun a := a.left ≫ fst X I
  invFun a := Over.homMk (lift a A.hom) (lift_snd _ _)
  left_inv a := by
    apply Over.OverMorphism.ext
    apply CartesianMonoidalCategory.hom_ext
    · exact lift_fst _ _
    · exact (lift_snd _ _).trans (Over.w a).symm
  right_inv a := lift_fst _ _

private def constantToFinal (X : SSet.{u}) :
    constantOver X ⟶ finalPushforward.obj (localObject X) :=
  (finalHom _ X).symm ((colored (constantOver X)).ι ≫ fst X I)

private theorem finalHom_constantToFinal {A : Over (I : SSet.{u})} {X : SSet.{u}}
    (a : A ⟶ constantOver X) :
    finalHom A X (a ≫ constantToFinal X) = (colored A).ι ≫ firstHom A X a := by
  rw [finalHom_precomp, constantToFinal, Equiv.apply_symm_apply, ← Category.assoc,
    coloredMap_ι, Category.assoc]
  rfl

private abbrev totalOverImpl {C D : SSet.{u}} (g : D ⟶ C) : Over (I : SSet.{u}) :=
  pullback (constantToFinal C) (finalPushforward.map (localMap g))

/-- The interval diagram formed by a fixed source diagram and the dependent
target label on the final-color subcomplex. -/
def totalOver {C D : SSet.{u}} (g : D ⟶ C) : Over (I : SSet.{u}) := totalOverImpl g

/-- The data represented by a probe of the interval diagram. -/
@[ext]
structure Probe {C D : SSet.{u}} (g : D ⟶ C) (A : Over (I : SSet.{u})) where
  base : A.left ⟶ C
  label : (colored A : SSet.{u}) ⟶ D
  comm : (colored A).ι ≫ base = label ≫ g

private def probeEquivImpl {C D : SSet.{u}} (g : D ⟶ C) (A : Over (I : SSet.{u})) :
    (A ⟶ totalOverImpl g) ≃ Probe g A where
  toFun f :=
    { base := firstHom A C (f ≫ pullback.fst _ _)
      label := finalHom A D (f ≫ pullback.snd _ _)
      comm := by
        rw [← finalHom_constantToFinal, ← finalHom_postcomp, Category.assoc, Category.assoc,
          pullback.condition] }
  invFun a :=
    pullback.lift ((firstHom A C).symm a.base) ((finalHom A D).symm a.label) (by
      apply (finalHom A C).injective
      rw [finalHom_constantToFinal, finalHom_postcomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        a.comm])
  left_inv f := by
    apply pullback.hom_ext <;>
      simp only [pullback.lift_fst, pullback.lift_snd, Equiv.symm_apply_apply]
  right_inv a := by
    cases a
    simp only [pullback.lift_fst, pullback.lift_snd, Equiv.apply_symm_apply]

/-- Probes are diagrams and compatible labels on the actual final-color
subcomplex of the probe. -/
def probeEquiv {C D : SSet.{u}} (g : D ⟶ C) (A : Over (I : SSet.{u})) :
    (A ⟶ totalOver g) ≃ Probe g A := probeEquivImpl g A

theorem probeEquiv_ext {C D : SSet.{u}} (g : D ⟶ C) {A : Over (I : SSet.{u})}
    {a b : A ⟶ totalOver g}
    (hb : (probeEquiv g A a).base = (probeEquiv g A b).base)
    (hl : (probeEquiv g A a).label = (probeEquiv g A b).label) : a = b := by
  apply (probeEquiv g A).injective
  cases ha : probeEquiv g A a
  cases hc : probeEquiv g A b
  simp only [ha, hc] at hb hl
  congr 1

theorem probeEquiv_precomp_base {C D : SSet.{u}} (g : D ⟶ C) {A B : Over (I : SSet.{u})}
    (a : A ⟶ B) (b : B ⟶ totalOver g) :
    (probeEquiv g A (a ≫ b)).base = a.left ≫ (probeEquiv g B b).base := by
  let z : totalOverImpl g ⟶ constantOver C := pullback.fst _ _
  let b' : B ⟶ totalOverImpl g := b
  change ((a ≫ b') ≫ z).left ≫ fst C I = a.left ≫ (b' ≫ z).left ≫ fst C I
  rw [Category.assoc, Over.comp_left, Category.assoc]

theorem probeEquiv_precomp_label {C D : SSet.{u}} (g : D ⟶ C) {A B : Over (I : SSet.{u})}
    (a : A ⟶ B) (b : B ⟶ totalOver g) :
    (probeEquiv g A (a ≫ b)).label = coloredMap a ≫ (probeEquiv g B b).label := by
  let b' : B ⟶ totalOverImpl g := b
  change (probeEquivImpl g A (a ≫ b')).label = coloredMap a ≫ (probeEquivImpl g B b').label
  dsimp only [probeEquivImpl, Equiv.coe_fn_mk]
  rw [Category.assoc, finalHom_precomp]

private abbrev color (K : SSet.{u}) (i : Fin 2) : K ⟶ (I : SSet.{u}) :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

abbrev diagramOver {X Y : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ (I : SSet.{u})) :
    Over.mk (a ≫ b) ⟶ Over.mk b := Over.homMk a rfl

private theorem color_apply {K : SSet.{u}} (i : Fin 2) {n : ℕ} (z : K _⦋n⦌)
    (j : Fin (n + 1)) : ((color K i).app (op ⦋n⦌) z) j = i := by
  rfl

/-- A probe over the zero endpoint has empty final-color subcomplex. -/
theorem colored_zero (K : SSet.{u}) :
    colored (Over.mk (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : K ⟶ I)) = ⊥ := by
  ext ⟨⟨n⟩⟩ z
  change (color K 0).app (op ⦋n⦌) z ∈ final.obj (op ⦋n⦌) ↔ False
  rw [stdSimplex.mem_face_iff]
  simp only [Finset.mem_singleton, color_apply]
  constructor
  · intro h
    cases h 0
  · exact False.elim

private theorem colored_one (K : SSet.{u}) : colored (Over.mk (color K 1)) = ⊤ := by
  ext ⟨⟨n⟩⟩ z
  change (color K 1).app (op ⦋n⦌) z ∈ final.obj (op ⦋n⦌) ↔ True
  rw [stdSimplex.mem_face_iff]
  simp only [Finset.mem_singleton, color_apply, implies_true]

private def coloredTop {A : Over (I : SSet.{u})} (h : colored A = ⊤) :
    (colored A : SSet.{u}) ≅ A.left :=
  Subcomplex.eqToIso h ≪≫ Subcomplex.topIso A.left

@[simp]
private theorem coloredTop_hom {A : Over (I : SSet.{u})} (h : colored A = ⊤) :
    (coloredTop h).hom = (colored A).ι := rfl

private theorem colored_ι_isIso {A : Over (I : SSet.{u})} (h : colored A = ⊤) :
    IsIso (colored A).ι := by
  rw [← coloredTop_hom h]
  infer_instance

private theorem coloredMap_isIso_of_le {X : SSet.{u}} (H : X.Subcomplex) (b : X ⟶ (I : SSet.{u}))
    (h : colored (Over.mk b) ≤ H) : IsIso (coloredMap (diagramOver H.ι b)) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro d
  apply (isIso_iff_bijective _).2
  constructor
  · intro x y eq
    apply Subtype.ext
    apply Subtype.ext
    have hxy := congrArg Subtype.val eq
    change x.val.val = y.val.val at hxy
    exact hxy
  · intro y
    exact ⟨⟨⟨y.val, h d y.property⟩, y.property⟩, rfl⟩

private theorem simplex_app_apply {m n : ℕ} (b : (Δ[n] : SSet.{u}) ⟶ I)
    (x : (Δ[n] : SSet.{u}) _⦋m⦌) (j : Fin (m + 1)) :
    (b.app (op ⦋m⦌) x) j = (SSet.yonedaEquiv b) (x j) := by
  have h := stdSimplex.map_objEquiv_op_apply (SSet.yonedaEquiv b) x
  rw [Equiv.symm_apply_apply] at h
  rw [← h]
  rfl

private theorem colored_simplex_le_horn {n : ℕ} (b : (Δ[n] : SSet.{u}) ⟶ I)
    (i : Fin (n + 1)) (hi : i ≠ 0) (hb : (SSet.yonedaEquiv b) 0 = 0) :
    colored (Over.mk b) ≤ horn n i := by
  rintro ⟨⟨m⟩⟩ (x : (Δ[n] : SSet.{u}) _⦋m⦌) hx
  rw [mem_horn_iff_notMem_range]
  refine ⟨0, hi.symm, ?_⟩
  rintro ⟨k, hk⟩
  change b.app (op ⦋m⦌) x ∈ final.obj (op ⦋m⦌) at hx
  have h1 := (stdSimplex.mem_face_iff _ _).1 hx k
  rw [simplex_app_apply] at h1
  change x k = 0 at hk
  rw [hk, hb] at h1
  exact (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))) h1

private theorem simplex_zero_or_one {n : ℕ} (b : (Δ[n] : SSet.{u}) ⟶ I) :
    (SSet.yonedaEquiv b) 0 = 0 ∨ b = color (Δ[n] : SSet.{u}) 1 := by
  by_cases hb : (SSet.yonedaEquiv b) 0 = 0
  · exact Or.inl hb
  · right
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    have h1 : (SSet.yonedaEquiv b) 0 = 1 := Fin.eq_one_of_ne_zero _ hb
    have hi := stdSimplex.monotone_apply (SSet.yonedaEquiv b) (Fin.zero_le i)
    have hc : (SSet.yonedaEquiv (color (Δ[n] : SSet.{u}) 1)) i = 1 := by
      rw [← Category.id_comp (color (Δ[n] : SSet.{u}) 1), SSet.yonedaEquiv_comp]
      exact color_apply 1 _ i
    rw [hc]
    change (SSet.yonedaEquiv b) 0 ≤ (SSet.yonedaEquiv b) i at hi
    rw [h1] at hi
    exact (Fin.le_last _).antisymm hi

private theorem extendProbe_of_coloredMap_isIso {C D : SSet.{u}} (g : D ⟶ C)
    {A B : Over (I : SSet.{u})} (a : A ⟶ B) (s : A ⟶ totalOver g)
    [IsIso (coloredMap a)] (b : B.left ⟶ C) (hb : a.left ≫ b = (probeEquiv g A s).base) :
    ∃ t : B ⟶ totalOver g, a ≫ t = s := by
  let l := inv (coloredMap a) ≫ (probeEquiv g A s).label
  have hc : (colored B).ι ≫ b = l ≫ g := by
    apply (cancel_epi (coloredMap a)).1
    calc
      coloredMap a ≫ (colored B).ι ≫ b = (colored A).ι ≫ a.left ≫ b := coloredMap_ι_assoc _ _
      _ = (probeEquiv g A s).label ≫ g := by rw [hb, (probeEquiv g A s).comm]
      _ = coloredMap a ≫ l ≫ g := by simp [l]
  let t := (probeEquiv g B).symm ⟨b, l, hc⟩
  have ht : probeEquiv g B t = ⟨b, l, hc⟩ := Equiv.apply_symm_apply _ _
  refine ⟨t, probeEquiv_ext g ?_ ?_⟩
  · rw [probeEquiv_precomp_base, ht]
    exact hb
  · rw [probeEquiv_precomp_label, ht]
    exact IsIso.hom_inv_id_assoc _ _

private theorem extendProbe_of_colored_eq_top {C D : SSet.{u}} (g : D ⟶ C)
    {A B : Over (I : SSet.{u})} (a : A ⟶ B) (s : A ⟶ totalOver g)
    (hA : colored A = ⊤) (l : B.left ⟶ D)
    (hl : (colored A).ι ≫ a.left ≫ l = (probeEquiv g A s).label) :
    ∃ t : B ⟶ totalOver g, a ≫ t = s := by
  let t := (probeEquiv g B).symm ⟨l ≫ g, (colored B).ι ≫ l, (Category.assoc _ _ _).symm⟩
  have ht : probeEquiv g B t = ⟨l ≫ g, (colored B).ι ≫ l, (Category.assoc _ _ _).symm⟩ :=
    Equiv.apply_symm_apply _ _
  refine ⟨t, probeEquiv_ext g ?_ ?_⟩
  · rw [probeEquiv_precomp_base, ht]
    let : IsIso (colored A).ι := colored_ι_isIso hA
    apply (cancel_epi (colored A).ι).1
    calc
      (colored A).ι ≫ a.left ≫ l ≫ g = ((colored A).ι ≫ a.left ≫ l) ≫ g := by
        simp only [Category.assoc]
      _ = (colored A).ι ≫ (probeEquiv g A s).base := by rw [hl, (probeEquiv g A s).comm]
  · rw [probeEquiv_precomp_label, ht]
    exact (coloredMap_ι_assoc a l).trans hl

/-- A square against the interval projection is the lifting problem for
the corresponding probe in the slice. -/
theorem hasLift_of_extendProbe {C D X Y : SSet.{u}} (g : D ⟶ C) {i : X ⟶ Y}
    {f : X ⟶ (totalOver g).left} {b : Y ⟶ (I : SSet.{u})}
    (sq : CommSq f i (totalOver g).hom b)
    (h : ∃ t : Over.mk b ⟶ totalOver g,
      diagramOver i b ≫ t = Over.homMk f sq.w) : sq.HasLift := by
  obtain ⟨t, ht⟩ := h
  exact CommSq.HasLift.mk' ⟨t.left, congrArg Over.Hom.left ht, Over.w t⟩

private theorem exists_fill_innerHorn {C : SSet.{u}} [C.Quasicategory] (n : ℕ)
    (k : Fin (n + 3)) (hk : 0 < k) (hn : k < Fin.last (n + 2))
    (c : (Λ[n + 2, k] : SSet.{u}) ⟶ C) :
    ∃ l : (Δ[n + 2] : SSet.{u}) ⟶ C, (horn (n + 2) k).ι ≫ l = c := by
  let sq : CommSq c (horn (n + 2) k).ι (terminal.from C) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  let : InnerFibration (terminal.from C) := (quasicategory_iff_innerFibration C).1 inferInstance
  have h := mem_innerFibrations (terminal.from C) _ (innerHornInclusions.intro k hk hn)
  obtain ⟨l⟩ := (h.sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_left⟩

/-- The projection of the correspondence of a functor is an inner fibration.
The final-color face of a mixed simplex is already contained in its inner
horn. A simplex of constant final color lifts entirely in the target. -/
theorem innerFibration_totalOver {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (g : D ⟶ C) : InnerFibration (totalOver g).hom := by
  constructor
  intro X Y a ha
  obtain @⟨n, k, hk, hn⟩ := ha
  constructor
  intro f b sq
  apply hasLift_of_extendProbe g sq
  let j := (horn (n + 2) k : (Δ[n + 2] : SSet.{u}).Subcomplex).ι
  let s : Over.mk (j ≫ b) ⟶ totalOver g := Over.homMk f sq.w
  let a := diagramOver j b
  rcases simplex_zero_or_one b with h | h
  · let : IsIso (coloredMap a) :=
      coloredMap_isIso_of_le _ b (colored_simplex_le_horn b k (ne_of_gt hk) h)
    let c := (probeEquiv g (Over.mk (j ≫ b)) s).base
    obtain ⟨l, hl⟩ := exists_fill_innerHorn n k hk hn c
    exact extendProbe_of_coloredMap_isIso g a s l hl
  · subst b
    let A := Over.mk (j ≫ color (Δ[n + 2] : SSet.{u}) 1)
    have hA : colored A = ⊤ := colored_one (Λ[n + 2, k] : SSet.{u})
    let L := (probeEquiv g A s).label
    let q := (coloredTop hA).inv ≫ L
    obtain ⟨l, hl⟩ := exists_fill_innerHorn n k hk hn q
    have hl : (colored A).ι ≫ j ≫ l = L := by
      change (colored A).ι ≫ (horn (n + 2) k).ι ≫ l = L
      rw [hl]
      change (colored A).ι ≫ (coloredTop hA).inv ≫ L = L
      rw [← coloredTop_hom hA, Iso.hom_inv_id_assoc]
    exact extendProbe_of_colored_eq_top g a s hA l hl

private abbrev constantProbe (K : SSet.{u}) (i : Fin 2) : Over (I : SSet.{u}) :=
  Over.mk (color K i)

private abbrev constantProbeMap {X Y : SSet.{u}} (a : X ⟶ Y) (i : Fin 2) :
    constantProbe X i ⟶ constantProbe Y i :=
  Over.homMk a (SSet.comp_const _ _)

private def endProbeEquiv {C D : SSet.{u}} (g : D ⟶ C) (K : SSet.{u}) (i : Fin 2) :
    (K ⟶ correspondenceFiber (totalOver g).hom i) ≃ (constantProbe K i ⟶ totalOver g) where
  toFun f := Over.homMk (f ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]; rfl)
  invFun f := pullback.lift f.left (stdSimplex.isTerminalObj₀.from K)
    (by rw [Over.w f, SSet.comp_const]; rfl)
  left_inv f := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv f := by
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _

private theorem endProbeEquiv_precomp {C D X Y : SSet.{u}} (g : D ⟶ C) (i : Fin 2)
    (a : X ⟶ Y) (f : Y ⟶ correspondenceFiber (totalOver g).hom i) :
    endProbeEquiv g X i (a ≫ f) = constantProbeMap a i ≫ endProbeEquiv g Y i f := by
  apply Over.OverMorphism.ext
  exact Category.assoc _ _ _

private def zeroProbe {C D : SSet.{u}} (g : D ⟶ C) (K : SSet.{u}) :
    Probe g (constantProbe K 0) ≃ (K ⟶ C) where
  toFun a := a.base
  invFun a :=
    let h := colored_zero K
    let init := h ▸ SSet.Subcomplex.isInitialBot (X := K)
    ⟨a, init.to D, init.hom_ext _ _⟩
  left_inv a := by
    apply Probe.ext
    · rfl
    · exact ((colored_zero K).symm ▸ SSet.Subcomplex.isInitialBot (X := K)).hom_ext _ _
  right_inv _ := rfl

private def oneProbe {C D : SSet.{u}} (g : D ⟶ C) (K : SSet.{u}) :
    Probe g (constantProbe K 1) ≃ (K ⟶ D) where
  toFun a := (coloredTop (colored_one K)).inv ≫ a.label
  invFun a := ⟨a ≫ g, (colored (constantProbe K 1)).ι ≫ a, (Category.assoc _ _ _).symm⟩
  left_inv a := by
    apply Probe.ext
    · change ((coloredTop (colored_one K)).inv ≫ a.label) ≫ g = a.base
      rw [Category.assoc, ← a.comm, ← coloredTop_hom (colored_one K), Iso.inv_hom_id_assoc]
    · change (colored (constantProbe K 1)).ι ≫ (coloredTop (colored_one K)).inv ≫ a.label = a.label
      rw [← coloredTop_hom (colored_one K), Iso.hom_inv_id_assoc]
  right_inv a := by
    change (coloredTop (colored_one K)).inv ≫ (colored (constantProbe K 1)).ι ≫ a = a
    rw [← coloredTop_hom (colored_one K), Iso.inv_hom_id_assoc]

private theorem oneProbe_precomp {C D X Y : SSet.{u}} (g : D ⟶ C)
    (a : X ⟶ Y) (f : constantProbe Y 1 ⟶ totalOver g) :
    oneProbe g X (probeEquiv g _ (constantProbeMap a 1 ≫ f)) =
      a ≫ oneProbe g Y (probeEquiv g _ f) := by
  change (coloredTop (colored_one X)).inv ≫
      (probeEquiv g _ (constantProbeMap a 1 ≫ f)).label = _
  rw [probeEquiv_precomp_label]
  have hc : (coloredTop (colored_one X)).inv ≫ coloredMap (constantProbeMap a 1) =
      a ≫ (coloredTop (colored_one Y)).inv := by
    apply (cancel_mono (coloredTop (colored_one Y)).hom).1
    rw [Category.assoc, coloredTop_hom, coloredMap_ι,
      ← coloredTop_hom (colored_one X), Iso.inv_hom_id_assoc, Category.assoc,
      ← coloredTop_hom (colored_one Y), Iso.inv_hom_id, Category.comp_id]
    rfl
  rw [← Category.assoc, hc, Category.assoc]
  rfl

private def representedIso {X Y : SSet.{u}} (H : ∀ K : SSet.{u}, (K ⟶ Y) ≃ (K ⟶ X))
    (hnat : ∀ {K L : SSet.{u}} (a : K ⟶ L) (b : L ⟶ Y), H K (a ≫ b) = a ≫ H L b) :
    X ≅ Y where
  hom := (H X).symm (𝟙 X)
  inv := H Y (𝟙 Y)
  hom_inv_id := by rw [← hnat, Category.comp_id, Equiv.apply_symm_apply]
  inv_hom_id := by
    apply (H Y).injective
    rw [hnat, Equiv.apply_symm_apply, Category.comp_id]

/-- The source vertex fiber of the constructed correspondence is
isomorphic to the original source. -/
def sourceFiberIso {C D : SSet.{u}} (g : D ⟶ C) :
    C ≅ correspondenceFiber (totalOver g).hom 0 :=
  representedIso (fun K ↦ (endProbeEquiv g K 0).trans ((probeEquiv g _).trans (zeroProbe g K)))
    (by intro K L a b
        exact (congrArg (fun t ↦ (probeEquiv g _ t).base) (endProbeEquiv_precomp g 0 a b)).trans
          (probeEquiv_precomp_base _ _ _))

/-- The target vertex fiber of the constructed correspondence is
isomorphic to the original target. -/
def targetFiberIso {C D : SSet.{u}} (g : D ⟶ C) :
    D ≅ correspondenceFiber (totalOver g).hom 1 :=
  representedIso (fun K ↦ (endProbeEquiv g K 1).trans ((probeEquiv g _).trans (oneProbe g K)))
    (by intro K L a b
        exact (congrArg (fun t ↦ oneProbe g K (probeEquiv g _ t)) (endProbeEquiv_precomp g 1 a b)).trans
          (oneProbe_precomp _ _ _))

/-- The product of a simplicial set with the interval, over the interval. -/
abbrev prism (K : SSet.{u}) : Over (I : SSet.{u}) := Over.mk (snd K I)

/-- The universal cylinder selects the original target diagram as its
final-color label. Its source coordinate is the composite with the functor. -/
def cylinderOver {C D : SSet.{u}} (g : D ⟶ C) : prism D ⟶ totalOver g :=
  (probeEquiv g (prism D)).symm ⟨fst D I ≫ g, (colored (prism D)).ι ≫ fst D I,
    (Category.assoc _ _ _).symm⟩

theorem cylinderOver_base {C D : SSet.{u}} (g : D ⟶ C) :
    (probeEquiv g (prism D) (cylinderOver g)).base = fst D I ≫ g :=
  congrArg Probe.base (Equiv.apply_symm_apply _ _)

theorem cylinderOver_label {C D : SSet.{u}} (g : D ⟶ C) :
    (probeEquiv g (prism D) (cylinderOver g)).label = (colored (prism D)).ι ≫ fst D I :=
  congrArg Probe.label (Equiv.apply_symm_apply _ _)

open IntervalCorrespondence in
/-- The edge of the universal cylinder at a target vertex, over the
forward edge of the interval. -/
def crossEdgeOver {C D : SSet.{u}} (g : D ⟶ C) (y : D _⦋0⦌) :
    Over.mk (𝟙 (I : SSet.{u})) ⟶ totalOver g :=
  (Over.homMk (intervalEdge y) (lift_snd _ _) : Over.mk (𝟙 _) ⟶ prism D) ≫ cylinderOver g

open IntervalCorrespondence in
theorem crossEdgeOver_base {C D : SSet.{u}} (g : D ⟶ C) (y : D _⦋0⦌) :
    (probeEquiv g _ (crossEdgeOver g y)).base = SSet.const (g.app (op ⦋0⦌) y) := by
  rw [crossEdgeOver, probeEquiv_precomp_base, cylinderOver_base]
  change intervalEdge y ≫ fst D I ≫ g = _
  rw [lift_fst_assoc, SSet.const_comp]

open IntervalCorrespondence in
theorem crossEdgeOver_label {C D : SSet.{u}} (g : D ⟶ C) (y : D _⦋0⦌) :
    (probeEquiv g _ (crossEdgeOver g y)).label =
      (colored (Over.mk (𝟙 (I : SSet.{u})))).ι ≫ SSet.const y := by
  rw [crossEdgeOver, probeEquiv_precomp_label, cylinderOver_label, coloredMap_ι_assoc]
  change (colored (Over.mk (𝟙 (I : SSet.{u})))).ι ≫ intervalEdge y ≫ fst D I = _
  rw [lift_fst]

private theorem initialColor_zero_of_finalEdge {n : ℕ} (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ I)
    (h : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫
      (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι ≫ b = 𝟙 I) :
    (SSet.yonedaEquiv b) 0 = 0 := by
  rw [← Category.assoc, LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion] at h
  have hx := congrArg (fun a : (I : SSet.{u}) ⟶ I ↦ SSet.yonedaEquiv a 0) h
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map, simplex_app_apply] at hx
  change (SSet.yonedaEquiv b) (Fin.last (0 + n + 1)).castSucc = 0 at hx
  have hm := stdSimplex.monotone_apply (SSet.yonedaEquiv b)
    (Fin.zero_le (Fin.last (0 + n + 1)).castSucc)
  change (SSet.yonedaEquiv b) 0 ≤ (SSet.yonedaEquiv b) (Fin.last (0 + n + 1)).castSucc at hm
  rw [hx] at hm
  exact le_antisymm hm (Fin.zero_le _)

/-- A cross edge is Cartesian if its source coordinate is an equivalence.
Its label is already specified on the last horn, whose source coordinate
extends by the outer horn criterion for equivalences. -/
private theorem isCartesianEdge_of_base_invStruct {C D : SSet.{u}} [C.Quasicategory] (g : D ⟶ C)
    (E : Over.mk (𝟙 (I : SSet.{u})) ⟶ totalOver g)
    (hInv : Nonempty (Edge.mk' (SSet.yonedaEquiv (probeEquiv g _ E).base)).InvStruct) :
    IsCartesianEdge (totalOver g).hom E.left := by
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn]
  intro n f b sq hEdge
  let j := (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι
  let s : Over.mk (j ≫ b) ⟶ totalOver g := Over.homMk f sq.w
  let a := diagramOver j b
  let e := LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} n
  have he : e ≫ j ≫ b = 𝟙 I := by
    rw [← sq.w, ← Category.assoc, hEdge]
    exact Over.w E
  let edgeIn : Over.mk (𝟙 (I : SSet.{u})) ⟶ Over.mk (j ≫ b) := Over.homMk e he
  have hs : edgeIn ≫ s = E := by
    apply Over.OverMorphism.ext
    exact hEdge
  have hb : e ≫ (probeEquiv g _ s).base = (probeEquiv g _ E).base :=
    ((probeEquiv_precomp_base g edgeIn s).symm).trans (congrArg (fun f ↦ (probeEquiv g _ f).base) hs)
  have hinv : Nonempty (Edge.mk' (SSet.yonedaEquiv
      (e ≫ (probeEquiv g _ s).base))).InvStruct := by
    rw [hb]
    exact hInv
  obtain ⟨l, hl⟩ := LeanFormalizations.Quasicategories.exists_lastOuterHornExtension_of_invStruct
    n (probeEquiv g _ s).base hinv
  have hLast : Fin.last (0 + n + 2) ≠ 0 := by
    intro hz
    have hc := congrArg Fin.val hz
    simp at hc
  let : IsIso (coloredMap a) := coloredMap_isIso_of_le _ b
    (colored_simplex_le_horn b _ hLast
      (initialColor_zero_of_finalEdge b he))
  exact hasLift_of_extendProbe g sq (extendProbe_of_coloredMap_isIso g a s l hl)

/-- The source coordinate of the specified cross edge is an identity, so
that edge is Cartesian. -/
theorem crossEdgeOver_isCartesian {C D : SSet.{u}} [C.Quasicategory] (g : D ⟶ C)
    (y : D _⦋0⦌) : IsCartesianEdge (totalOver g).hom (crossEdgeOver g y).left := by
  apply isCartesianEdge_of_base_invStruct g (crossEdgeOver g y)
  rw [crossEdgeOver_base]
  refine ⟨(Edge.InvStruct.invStructId (g.app (op ⦋0⦌) y)).ofEq ?_⟩
  rw [Edge.mk'_edge, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
    stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]

private def sourceOver {C D : SSet.{u}} (g : D ⟶ C) : constantProbe C 0 ⟶ totalOver g :=
  endProbeEquiv g C 0 (sourceFiberIso g).hom

private def targetOver {C D : SSet.{u}} (g : D ⟶ C) : constantProbe D 1 ⟶ totalOver g :=
  endProbeEquiv g D 1 (targetFiberIso g).hom

private theorem probeEquiv_sourceOver {C D : SSet.{u}} (g : D ⟶ C) :
    probeEquiv g _ (sourceOver g) = (zeroProbe g C).symm (𝟙 C) := by
  change probeEquiv g _ (endProbeEquiv g C 0
    ((endProbeEquiv g C 0).symm ((probeEquiv g _).symm ((zeroProbe g C).symm (𝟙 C))))) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem probeEquiv_targetOver {C D : SSet.{u}} (g : D ⟶ C) :
    probeEquiv g _ (targetOver g) = (oneProbe g D).symm (𝟙 D) := by
  change probeEquiv g _ (endProbeEquiv g D 1
    ((endProbeEquiv g D 1).symm ((probeEquiv g _).symm ((oneProbe g D).symm (𝟙 D))))) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

open IntervalCorrespondence in
private def cylinderFace (K : SSet.{u}) (i : Fin 2) : constantProbe K i ⟶ prism K :=
  Over.homMk (intervalFace K i) (lift_snd _ _)

open IntervalCorrespondence in
private theorem cylinderOver_atSource {C D : SSet.{u}} (g : D ⟶ C) :
    cylinderFace D 0 ≫ cylinderOver g = constantProbeMap g 0 ≫ sourceOver g := by
  apply probeEquiv_ext g
  · rw [probeEquiv_precomp_base, probeEquiv_precomp_base, cylinderOver_base, probeEquiv_sourceOver]
    change intervalFace D 0 ≫ fst D I ≫ g = g ≫ 𝟙 C
    rw [lift_fst_assoc, Category.id_comp, Category.comp_id]
  · exact ((colored_zero D).symm ▸ SSet.Subcomplex.isInitialBot (X := D)).hom_ext _ _

open IntervalCorrespondence in
private theorem cylinderOver_atTarget {C D : SSet.{u}} (g : D ⟶ C) :
    cylinderFace D 1 ≫ cylinderOver g = targetOver g := by
  apply probeEquiv_ext g
  · rw [probeEquiv_precomp_base, cylinderOver_base, probeEquiv_targetOver]
    change intervalFace D 1 ≫ fst D I ≫ g = 𝟙 D ≫ g
    rw [lift_fst_assoc]
  · rw [probeEquiv_precomp_label, cylinderOver_label, probeEquiv_targetOver, coloredMap_ι_assoc]
    change (colored (constantProbe D 1)).ι ≫ intervalFace D 1 ≫ fst D I = _ ≫ 𝟙 D
    rw [lift_fst]

/-- The interval correspondence uses the actual endpoint fiber
isomorphisms of the dependent-product model. -/
@[expose]
def correspondence {C D : SSet.{u}} (g : D ⟶ C) : IntervalCorrespondence C D where
  total := (totalOver g).left
  projection := (totalOver g).hom
  source := (sourceFiberIso g).hom
  target := (targetFiberIso g).hom
  sourceEquivalence := SSet.categoricalEquivalences.of_isIso _
  targetEquivalence := SSet.categoricalEquivalences.of_isIso _

/-- The specified comparison to the source fiber is an isomorphism. -/
instance correspondence_source_isIso {C D : SSet.{u}} (g : D ⟶ C) :
    IsIso (correspondence g).source := inferInstanceAs (IsIso (sourceFiberIso g).hom)

/-- The specified comparison to the target fiber is an isomorphism. -/
instance correspondence_target_isIso {C D : SSet.{u}} (g : D ⟶ C) :
    IsIso (correspondence g).target := inferInstanceAs (IsIso (targetFiberIso g).hom)

/-- The universal cylinder with its prescribed endpoint maps in the
constructed correspondence. -/
def associatedRightCylinder {C D : SSet.{u}} (g : D ⟶ C) :
    (correspondence g).Cylinder (g ≫ (correspondence g).sourceInclusion)
      (correspondence g).targetInclusion where
  hom := (cylinderOver g).left
  over := Over.w _
  atSource := congrArg Over.Hom.left (cylinderOver_atSource g)
  atTarget := congrArg Over.Hom.left (cylinderOver_atTarget g)

/-- The associated right cylinder has the underlying map of the universal probe. -/
theorem associatedRightCylinder_hom {C D : SSet.{u}} (g : D ⟶ C) :
    (associatedRightCylinder g).hom = (cylinderOver g).left := by
  unfold associatedRightCylinder
  rfl

/-- The actual component of the universal cylinder is its specified cross edge. -/
theorem associatedRightCylinder_edge {C D : SSet.{u}} (g : D ⟶ C) (y : D _⦋0⦌) :
    IntervalCorrespondence.intervalEdge y ≫ (associatedRightCylinder g).hom =
      (crossEdgeOver g y).left := by
  rfl

/-- The actual components of the universal cylinder are Cartesian. -/
theorem associatedRightCylinder_edge_isCartesian {C D : SSet.{u}} [C.Quasicategory]
    (g : D ⟶ C) (y : D _⦋0⦌) :
    IsCartesianEdge (correspondence g).projection
      (IntervalCorrespondence.intervalEdge y ≫ (associatedRightCylinder g).hom) := by
  rw [associatedRightCylinder_edge]
  exact crossEdgeOver_isCartesian g y

/-- The right functor is associated to the interval correspondence by
its raised cylinder and the actual Cartesian edges. -/
theorem isAssociatedRight {C D : SSet.{u}} [C.Quasicategory] (g : D ⟶ C) :
    (correspondence g).IsAssociatedRight g :=
  ⟨associatedRightCylinder g, associatedRightCylinder_edge_isCartesian g⟩

private theorem color_yoneda (i : Fin 2) (j : Fin 2) :
    SSet.yonedaEquiv (color (I : SSet.{u}) i) j = i := by
  rw [← Category.id_comp (color (I : SSet.{u}) i), SSet.yonedaEquiv_comp]
  exact color_apply _ _ _

private theorem intervalEdge_cases (f : (I : SSet.{u}) ⟶ I) :
    f = color I 0 ∨ f = 𝟙 I ∨ f = color I 1 := by
  rcases simplex_zero_or_one f with h0 | h1
  · by_cases ht : SSet.yonedaEquiv f 1 = 0
    · left
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro j
      rw [color_yoneda]
      fin_cases j
      · exact h0
      · exact ht
    · right
      left
      have h1 := Fin.eq_one_of_ne_zero _ ht
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro j
      fin_cases j
      · exact h0
      · exact h1
  · exact Or.inr (Or.inr h1)

open IntervalCorrespondence in
/-- The target of a universal cross edge is the vertex in the strict
one fiber specified by its label. -/
theorem crossEdgeOver_atTarget {C D : SSet.{u}} (g : D ⟶ C) (y : D _⦋0⦌) :
    SSet.stdSimplex.δ (0 : Fin 2) ≫ (crossEdgeOver g y).left =
      SSet.const y ≫ (targetFiberIso g).hom ≫ pullback.fst _ _ := by
  have h : SSet.stdSimplex.δ (0 : Fin 2) ≫ intervalEdge y =
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) ≫ intervalFace D 1 := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, lift_fst, Category.comp_id]
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, lift_snd,
        SSet.comp_const, SSet.stdSimplex.δ_zero_eq_const]
  change SSet.stdSimplex.δ (0 : Fin 2) ≫ intervalEdge y ≫ (cylinderOver g).left = _
  rw [← Category.assoc, h, Category.assoc]
  exact congrArg (SSet.const y ≫ ·) (congrArg Over.Hom.left (cylinderOver_atTarget g))

/-- The dependent-product interval correspondence is Cartesian over the
walking arrow. Nondegenerate base edges lift by the universal cylinder,
and degenerate base edges lift by degenerate edges. -/
theorem isCartesianFibration_totalOver {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (g : D ⟶ C) : IsCartesianFibration (totalOver g).hom := by
  let : InnerFibration (totalOver g).hom := innerFibration_totalOver g
  refine ⟨inferInstance, ?_⟩
  intro f y hy
  have degenerateLift (i : Fin 2) (hf : f = color I i) :
      ∃ f' : (I : SSet.{u}) ⟶ (totalOver g).left,
        SSet.stdSimplex.δ (0 : Fin 2) ≫ f' = y ∧ f' ≫ (totalOver g).hom = f ∧
          IsCartesianEdge (totalOver g).hom f' := by
    let z := SSet.yonedaEquiv y
    refine ⟨SSet.const z, ?_, ?_, isPCartesianEdge_const _ _⟩
    · rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    · rw [SSet.const_comp, ← SSet.yonedaEquiv_comp]
      rw [hy, hf, SSet.comp_const, SSet.yonedaEquiv_const]
  rcases intervalEdge_cases f with h0 | h | h1
  · exact degenerateLift 0 h0
  · subst f
    rw [Category.comp_id, SSet.stdSimplex.δ_zero_eq_const] at hy
    let z : (Δ[0] : SSet.{u}) ⟶ correspondenceFiber (totalOver g).hom 1 :=
      pullback.lift y (𝟙 _) (hy.trans (Category.id_comp _).symm)
    let w := SSet.yonedaEquiv (z ≫ (targetFiberIso g).inv)
    refine ⟨(crossEdgeOver g w).left, ?_, Over.w _, crossEdgeOver_isCartesian g w⟩
    rw [crossEdgeOver_atTarget, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    rw [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
  · exact degenerateLift 1 h1

/-- The model correspondence has a Cartesian projection. -/
theorem isCartesianFibration_correspondence {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (g : D ⟶ C) : IsCartesianFibration (correspondence g).projection :=
  isCartesianFibration_totalOver g

/-- **HTT Proposition 5.2.1.3(1).** Every functor of quasicategories is
associated to a Cartesian interval correspondence whose specified
endpoint comparisons are isomorphisms. -/
theorem exists_cartesianIntervalCorrespondence {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (g : D ⟶ C) : ∃ M : IntervalCorrespondence C D,
      IsCartesianFibration M.projection ∧ IsIso M.source ∧ IsIso M.target ∧ M.IsAssociatedRight g :=
  ⟨correspondence g, isCartesianFibration_correspondence g, inferInstance, inferInstance,
    isAssociatedRight g⟩

/-- An equivalence over a categorical fibration can be factored through a
trivial Kan fibration with a retraction over the original base. -/
private theorem exists_retractedFactorization {X Y S : SSet.{u}} (s : X ⟶ Y) (p : Y ⟶ S)
    (hp : categoricalFibrations (s ≫ p)) (hs : categoricalEquivalences s) :
    ∃ (W : SSet.{u}) (i : X ⟶ W) (r : W ⟶ Y) (v : W ⟶ X),
      i ≫ r = s ∧ categoricalEquivalences i ∧ (monomorphisms SSet.{u}).rlp r ∧
      i ≫ v = 𝟙 X ∧ v ≫ s ≫ p = r ≫ p := by
  let F := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp s
  have hi : categoricalEquivalences F.i := categoricalEquivalences.of_postcomp F.i F.p
    (categoricalEquivalence_of_rlp_monomorphisms F.hp) (F.fac.symm ▸ hs)
  have sq : CommSq (𝟙 X) F.i (s ≫ p) (F.p ≫ p) := ⟨by
    rw [Category.id_comp, ← Category.assoc, F.fac]⟩
  obtain ⟨v⟩ := ((hp F.i ⟨F.hi, hi⟩).sq_hasLift sq).exists_lift
  exact ⟨F.Z, F.i, F.p, v.l, F.fac, hi, F.hp, v.fac_left, v.fac_right⟩

/-- Extend prescribed data in the source when the image of the data already
extends over the target, preserving the original map to the base. -/
private theorem exists_extension_over_of_image_extension {X Y S A B : SSet.{u}}
    (s : X ⟶ Y) (p : Y ⟶ S) (hp : categoricalFibrations (s ≫ p)) (hs : categoricalEquivalences s)
    (j : A ⟶ B) [Mono j] (a : A ⟶ X) (b : B ⟶ Y) (w : a ≫ s = j ≫ b) :
    ∃ l : B ⟶ X, j ≫ l = a ∧ l ≫ s ≫ p = b ≫ p := by
  obtain ⟨W, i, r, v, hi, _, hr, hiv, hv⟩ := exists_retractedFactorization s p hp hs
  have sq : CommSq (a ≫ i) j r b := ⟨by rw [Category.assoc, hi, w]⟩
  obtain ⟨l⟩ := ((hr j inferInstance).sq_hasLift sq).exists_lift
  refine ⟨l.l ≫ v, ?_, ?_⟩
  · rw [← Category.assoc, l.fac_left, Category.assoc, hiv, Category.comp_id]
  · rw [Category.assoc, hv, ← Category.assoc, l.fac_right]

private theorem isCartesianEdge_of_image_of_equivalence {X Y S : SSet.{u}}
    (s : X ⟶ Y) (p : Y ⟶ S) (hp : categoricalFibrations (s ≫ p)) (hs : categoricalEquivalences s)
    (e : (I : SSet.{u}) ⟶ X) (he : IsCartesianEdge p (e ≫ s)) : IsCartesianEdge (s ≫ p) e := by
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn] at he ⊢
  intro n a b sq hedge
  have sq' : CommSq (a ≫ s) (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι p b :=
    ⟨(Category.assoc _ _ _).trans sq.w⟩
  obtain ⟨fill⟩ := (he n sq' (by rw [← Category.assoc, hedge])).exists_lift
  obtain ⟨l, h₁, h₂⟩ := exists_extension_over_of_image_extension s p hp hs _ a fill.l fill.fac_left.symm
  exact CommSq.HasLift.mk' ⟨l, h₁, h₂.trans fill.fac_right⟩

private theorem mono_lastOuterHornFinalEdge (n : ℕ) :
    Mono (LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} n) := by
  let e := LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} n
  let j := (horn (0 + n + 2) (Fin.last (0 + n + 2)) :
    (Δ[0 + n + 2] : SSet.{u}).Subcomplex).ι
  suffices Mono (e ≫ j) from mono_of_mono e j
  rw [LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion]
  have hlt : (Fin.last (0 + n + 1)).castSucc < Fin.last (0 + n + 2) := Fin.castSucc_lt_last _
  let q := SimplexCategory.mkOfLe (Fin.last (0 + n + 1)).castSucc
    (Fin.last (0 + n + 2)) hlt.le
  let : Mono q := by
    apply SimplexCategory.mono_iff_injective.2
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hlt.ne hab).elim
    · exact (hlt.ne hab.symm).elim
    · rfl
  change Mono (SSet.stdSimplex.map q)
  have hApp (d : SimplexCategoryᵒᵖ) : Mono ((SSet.stdSimplex.map q).app d) := by
    apply (mono_iff_injective _).2
    intro x y h
    apply stdSimplex.objEquiv.injective
    apply (cancel_mono q).1
    exact congrArg stdSimplex.objEquiv h
  exact NatTrans.mono_of_mono_app _

private theorem isCartesianEdge_image_of_rlp_monomorphisms {X Y S : SSet.{u}}
    (r : X ⟶ Y) (p : Y ⟶ S) (hr : (monomorphisms SSet.{u}).rlp r)
    (e : (I : SSet.{u}) ⟶ X) (he : IsCartesianEdge (r ≫ p) e) :
    IsCartesianEdge p (e ≫ r) := by
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn] at he ⊢
  intro n a b sq h
  let k := LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} n
  let : Mono k := mono_lastOuterHornFinalEdge n
  have edgeSq : CommSq e k r a := ⟨h.symm⟩
  obtain ⟨liftHorn⟩ := ((hr k inferInstance).sq_hasLift edgeSq).exists_lift
  have sq' : CommSq liftHorn.l (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι (r ≫ p) b := ⟨by
    rw [← Category.assoc, liftHorn.fac_right, sq.w]⟩
  obtain ⟨l⟩ := (he n sq' liftHorn.fac_left).exists_lift
  exact CommSq.HasLift.mk' ⟨l.l ≫ r, by rw [← Category.assoc, l.fac_left, liftHorn.fac_right],
    by rw [Category.assoc, l.fac_right]⟩

/-- A categorical equivalence over the base between categorical fibrations
preserves and reflects Cartesian edges. -/
theorem isCartesianEdge_iff_of_equivalence_over {X Y S : SSet.{u}}
    (s : X ⟶ Y) (p : Y ⟶ S) (hp : categoricalFibrations p)
    (hsp : categoricalFibrations (s ≫ p)) (hs : categoricalEquivalences s)
    (e : (I : SSet.{u}) ⟶ X) :
    IsCartesianEdge (s ≫ p) e ↔ IsCartesianEdge p (e ≫ s) := by
  refine ⟨?_, isCartesianEdge_of_image_of_equivalence s p hsp hs e⟩
  intro he
  obtain ⟨W, i, r, v, hi, hCatI, hr, hiv, hv⟩ := exists_retractedFactorization s p hsp hs
  have hvEquiv : categoricalEquivalences v := categoricalEquivalences.of_precomp i v hCatI
    (hiv.symm ▸ categoricalEquivalences.id_mem _)
  have hvFib : categoricalFibrations (v ≫ s ≫ p) := by
    rw [hv]
    exact categoricalFibrations.comp_mem _ _ (fun _ _ k hk ↦ hr k hk.1) hp
  have hImage : IsCartesianEdge (s ≫ p) ((e ≫ i) ≫ v) := by
    rw [Category.assoc, hiv, Category.comp_id]
    exact he
  have hLift := isCartesianEdge_of_image_of_equivalence v (s ≫ p) hvFib hvEquiv (e ≫ i) hImage
  rw [hv] at hLift
  have hCart := isCartesianEdge_image_of_rlp_monomorphisms r p hr (e ≫ i) hLift
  rwa [Category.assoc, hi] at hCart

private theorem isCartesianFibration_precomp_of_equivalence {X Y S : SSet.{u}}
    (s : X ⟶ Y) (p : Y ⟶ S) (hp : categoricalFibrations p)
    (hsp : categoricalFibrations (s ≫ p)) (hs : categoricalEquivalences s)
    (h : IsCartesianFibration p) : IsCartesianFibration (s ≫ p) := by
  refine ⟨((quasicategoryIsofibrations_iff _).1
    (categoricalFibrations_le_quasicategoryIsofibrations _ hsp)).1, ?_⟩
  intro f x hx
  obtain ⟨e, heTarget, heBase, he⟩ := h.2 f (x ≫ s) (by simpa [Category.assoc] using hx)
  obtain ⟨W, i, r, v, hi, hiEquiv, hr, hiv, hv⟩ := exists_retractedFactorization s p hsp hs
  let d : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
  have sq : CommSq (x ≫ i) d r e := ⟨by rw [Category.assoc, hi, heTarget]⟩
  obtain ⟨l⟩ := ((hr d (monomorphisms.infer_property d)).sq_hasLift sq).exists_lift
  have hrFib : categoricalFibrations (r ≫ p) :=
    categoricalFibrations.comp_mem _ _ (fun _ _ k hk ↦ hr k hk.1) hp
  have hvFib : categoricalFibrations (v ≫ s ≫ p) := hv.symm ▸ hrFib
  have hvEquiv : categoricalEquivalences v :=
    categoricalEquivalences.of_precomp i v hiEquiv (hiv.symm ▸ categoricalEquivalences.id_mem _)
  have hl : IsCartesianEdge (r ≫ p) l.l :=
    (isCartesianEdge_iff_of_equivalence_over r p hp hrFib
      (categoricalEquivalence_of_rlp_monomorphisms hr) l.l).2 (l.fac_right.symm ▸ he)
  refine ⟨l.l ≫ v, ?_, ?_, ?_⟩
  · change d ≫ (l.l ≫ v) = x
    rw [← Category.assoc, l.fac_left, Category.assoc, hiv, Category.comp_id]
  · rw [Category.assoc, hv, ← Category.assoc, l.fac_right, heBase]
  · exact (isCartesianEdge_iff_of_equivalence_over v (s ≫ p) hsp hvFib hvEquiv l.l).1
      (hv.symm ▸ hl)

/-- A categorical equivalence over the base between categorical fibrations
transports Cartesian fibrations. The transported lifts are edges over the original base edges. -/
theorem isCartesianFibration_iff_of_equivalence_over {X Y S : SSet.{u}}
    (s : X ⟶ Y) (p : Y ⟶ S) (hp : categoricalFibrations p)
    (hsp : categoricalFibrations (s ≫ p)) (hs : categoricalEquivalences s) :
    IsCartesianFibration (s ≫ p) ↔ IsCartesianFibration p := by
  refine ⟨?_, isCartesianFibration_precomp_of_equivalence s p hp hsp hs⟩
  intro h
  obtain ⟨W, i, r, v, _, hiEquiv, hr, hiv, hv⟩ := exists_retractedFactorization s p hsp hs
  obtain ⟨j, _, hj, _⟩ := exists_coherentSection_of_rlp_monomorphisms hr
  have hjEquiv : categoricalEquivalences j := categoricalEquivalences.of_postcomp j r
    (categoricalEquivalence_of_rlp_monomorphisms hr) (hj.symm ▸ categoricalEquivalences.id_mem _)
  have hvEquiv : categoricalEquivalences v :=
    categoricalEquivalences.of_precomp i v hiEquiv (hiv.symm ▸ categoricalEquivalences.id_mem _)
  have hw : (j ≫ v) ≫ (s ≫ p) = p := by
    rw [Category.assoc, hv, ← Category.assoc, hj, Category.id_comp]
  exact hw ▸ isCartesianFibration_precomp_of_equivalence (j ≫ v) (s ≫ p) hsp
    (hw.symm ▸ hp) (categoricalEquivalences.comp_mem _ _ hjEquiv hvEquiv) h

/-- A categorical equivalence over the base between categorical fibrations
transports coCartesian fibrations. For interval correspondences, this supplies the
transport of the coCartesian structure used in HTT Corollary 5.2.2.5. -/
theorem isCocartesianFibration_iff_of_equivalence_over {X Y S : SSet.{u}}
    (s : X ⟶ Y) (p : Y ⟶ S) (hp : categoricalFibrations p)
    (hsp : categoricalFibrations (s ≫ p)) (hs : categoricalEquivalences s) :
    IsCocartesianFibration (s ≫ p) ↔ IsCocartesianFibration p := by
  unfold IsCocartesianFibration
  rw [Functor.map_comp]
  exact isCartesianFibration_iff_of_equivalence_over (opFunctor.map s) (opFunctor.map p)
    ((categoricalFibrations_op_iff p).2 hp)
    (by simpa only [Functor.map_comp] using (categoricalFibrations_op_iff (s ≫ p)).2 hsp)
    ((categoricalEquivalences_op_iff s).2 hs)

/-- A categorical equivalence over the base between categorical fibrations
preserves and reflects coCartesian edges, by opposition. -/
theorem isCocartesianEdge_iff_of_equivalence_over {X Y S : SSet.{u}}
    (s : X ⟶ Y) (p : Y ⟶ S) (hp : categoricalFibrations p)
    (hsp : categoricalFibrations (s ≫ p)) (hs : categoricalEquivalences s)
    (e : (I : SSet.{u}) ⟶ X) :
    IsCocartesianEdge (s ≫ p) e ↔ IsCocartesianEdge p (e ≫ s) := by
  have hp' := (categoricalFibrations_op_iff p).2 hp
  have hsp' := (categoricalFibrations_op_iff (s ≫ p)).2 hsp
  rw [Functor.map_comp] at hsp'
  unfold IsCocartesianEdge
  rw [Functor.map_comp, LeanFormalizations.Quasicategories.opEdgeMap_comp]
  exact isCartesianEdge_iff_of_equivalence_over _ _ hp' hsp'
    ((categoricalEquivalences_op_iff s).2 hs) _

-- The right and left associated functors use the same cylinder comparison;
-- only the prescribed diagrams and the property of their component edges vary.
private theorem exists_cylinder_iff_of_equivalence {C D K : SSet.{u}}
    (M₀ M : IntervalCorrespondence C D) (s : M₀.total ⟶ M.total)
    (left₀ right₀ : K ⟶ M₀.total) (left right : K ⟶ M.total)
    (w : s ≫ M.projection = M₀.projection)
    (hleft : left₀ ≫ s = left) (hright : right₀ ≫ s = right) (hs : categoricalEquivalences s)
    (h₀Fib : categoricalFibrations M₀.projection) (hFib : categoricalFibrations M.projection)
    (P : ∀ {Z : SSet.{u}}, (Z ⟶ I) → (I ⟶ Z) → Prop)
    (hP : ∀ {X Y : SSet.{u}} (t : X ⟶ Y) (p : Y ⟶ I),
      categoricalFibrations p → categoricalFibrations (t ≫ p) → categoricalEquivalences t →
      ∀ e : I ⟶ X, P (t ≫ p) e ↔ P p (e ≫ t)) :
    (∃ F : M₀.Cylinder left₀ right₀, ∀ y, P M₀.projection (IntervalCorrespondence.intervalEdge y ≫ F.hom)) ↔
      (∃ F : M.Cylinder left right, ∀ y, P M.projection (IntervalCorrespondence.intervalEdge y ≫ F.hom)) := by
  have hComp : categoricalFibrations (s ≫ M.projection) := w.symm ▸ h₀Fib
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨⟨F.hom ≫ s, ?_, ?_, ?_⟩, ?_⟩
    · rw [Category.assoc, w, F.over]
    · rw [← Category.assoc, F.atSource, hleft]
    · rw [← Category.assoc, F.atTarget, hright]
    · intro y
      rw [← Category.assoc]
      exact (hP s M.projection hFib hComp hs _).1
        (w.symm ▸ hF y)
  · rintro ⟨F, hF⟩
    obtain ⟨W, i, r, v, hi, hiEquiv, hr, hiv, hv⟩ := exists_retractedFactorization s M.projection hComp hs
    have hrEquiv : categoricalEquivalences r := categoricalEquivalence_of_rlp_monomorphisms hr
    have hvEquiv : categoricalEquivalences v := categoricalEquivalences.of_precomp i v hiEquiv
      (hiv.symm ▸ categoricalEquivalences.id_mem _)
    have hrFib : categoricalFibrations (r ≫ M.projection) :=
      categoricalFibrations.comp_mem _ _ (fun _ _ q hq ↦ hr q hq.1) hFib
    have hvOver : v ≫ M₀.projection = r ≫ M.projection := by rw [← w, hv]
    let j := K ◁ (boundary 1).ι
    have hMonoApp (d : SimplexCategoryᵒᵖ) : Mono (j.app d) := by
      apply (mono_iff_injective _).2
      rintro ⟨a, x⟩ ⟨b, y⟩ e
      change (a, x.1) = (b, y.1) at e
      exact Prod.ext (congrArg (fun z : K.obj d × (I : SSet.{u}).obj d ↦ z.1) e)
        (Subtype.ext (congrArg (fun z : K.obj d × (I : SSet.{u}).obj d ↦ z.2) e))
    let : Mono j := NatTrans.mono_of_mono_app j
    let a := boundaryOneFamily left₀ right₀
    have sq : CommSq (a ≫ i) j r F.hom := ⟨by
      rw [Category.assoc, hi]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨z, x⟩
      let k := stdSimplex.asOrderHom x.1 0
      have hx : x = boundaryEndpointSimplex k := boundaryOne_is_endpoint x
      change s.app d (a.app d (z, x)) = F.hom.app d (z, x.1)
      rw [hx, boundaryOneFamily_app_endpoint]
      by_cases hk : k = 0
      · rw [hk, ite_eq_left rfl]
        have hLeft := ConcreteCategory.congr_hom (NatTrans.congr_app F.atSource d) z
        have hComp := ConcreteCategory.congr_hom
          (NatTrans.congr_app hleft d) z
        exact hComp.trans hLeft.symm
      · have hk' : k = 1 := (show ∀ j : Fin 2, j ≠ 0 → j = 1 by decide) k hk
        rw [hk', ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
        have hRight := ConcreteCategory.congr_hom (NatTrans.congr_app F.atTarget d) z
        have hComp := ConcreteCategory.congr_hom (NatTrans.congr_app hright d) z
        exact hComp.trans hRight.symm⟩
    obtain ⟨l⟩ := ((hr j inferInstance).sq_hasLift sq).exists_lift
    have hBoundary : j ≫ l.l ≫ v = a := by
      rw [← Category.assoc, l.fac_left, Category.assoc, hiv, Category.comp_id]
    have hEnd (k : Fin 2) : IntervalCorrespondence.intervalFace K k ≫ (l.l ≫ v) =
        if k = 0 then left₀ else right₀ := by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro z
      let x : (∂Δ[1] : SSet.{u}).obj d := boundaryEndpointSimplex k
      let pair : (K ⊗ (∂Δ[1] : SSet.{u})).obj d := (z, x)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hBoundary d) pair).trans
        (boundaryOneFamily_app_endpoint _ _ k z)
    refine ⟨⟨l.l ≫ v, ?_, hEnd 0, hEnd 1⟩, ?_⟩
    · rw [Category.assoc, hvOver, ← Category.assoc, l.fac_right, F.over]
    · intro y
      let e := IntervalCorrespondence.intervalEdge y ≫ l.l
      have he : P M.projection (e ≫ r) := by
        dsimp only [e]
        rw [Category.assoc, l.fac_right]
        exact hF y
      have hrEdge := (hP r M.projection
        hFib hrFib hrEquiv e).2 he
      have hvEdge := (hP v M₀.projection
        h₀Fib (hvOver.symm ▸ hrFib) hvEquiv e).1 (hvOver.symm ▸ hrEdge)
      simpa only [e, Category.assoc] using hvEdge

/-- **HTT Proposition 5.2.1.3(2).** The associated right functor is carried
in either direction by a categorical equivalence of Cartesian correspondences
which commutes with the specified source and target diagrams. -/
theorem isAssociatedRight_iff_of_equivalence {C D : SSet.{u}}
    (M₀ M : IntervalCorrespondence C D) (s : M₀.total ⟶ M.total) (g : D ⟶ C)
    (w : s ≫ M.projection = M₀.projection)
    (hs₀ : M₀.sourceInclusion ≫ s = M.sourceInclusion)
    (hs₁ : M₀.targetInclusion ≫ s = M.targetInclusion) (hs : categoricalEquivalences s)
    (h₀ : IsCartesianFibration M₀.projection) (h : IsCartesianFibration M.projection) :
    M₀.IsAssociatedRight g ↔ M.IsAssociatedRight g :=
  exists_cylinder_iff_of_equivalence M₀ M s (g ≫ M₀.sourceInclusion) M₀.targetInclusion
    (g ≫ M.sourceInclusion) M.targetInclusion w (by rw [Category.assoc, hs₀]) hs₁ hs
    h₀.categoricalFibrations h.categoricalFibrations IsCartesianEdge isCartesianEdge_iff_of_equivalence_over

/-- The coCartesian dual of HTT Proposition 5.2.1.3(2), used in the proof of
Proposition 5.2.2.6 (April 2017, printed pp. 341–342,
[PDF pp. 359–360](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=359)). The original left
functor is associated to either correspondence precisely when it is
associated to the other, with both specified endpoint inclusions preserved. -/
theorem isAssociatedLeft_iff_of_equivalence {C D : SSet.{u}}
    (M₀ M : IntervalCorrespondence C D) (s : M₀.total ⟶ M.total) (f : C ⟶ D)
    (w : s ≫ M.projection = M₀.projection)
    (hs₀ : M₀.sourceInclusion ≫ s = M.sourceInclusion)
    (hs₁ : M₀.targetInclusion ≫ s = M.targetInclusion) (hs : categoricalEquivalences s)
    (h₀ : IsCocartesianFibration M₀.projection) (h : IsCocartesianFibration M.projection) :
    M₀.IsAssociatedLeft f ↔ M.IsAssociatedLeft f :=
  exists_cylinder_iff_of_equivalence M₀ M s M₀.sourceInclusion (f ≫ M₀.targetInclusion)
    M.sourceInclusion (f ≫ M.targetInclusion) w hs₀ (by rw [Category.assoc, hs₁]) hs
    h₀.categoricalFibrations h.categoricalFibrations IsCocartesianEdge isCocartesianEdge_iff_of_equivalence_over

open MarkedSSet in
private theorem exists_markedExtension_atFinal {A X : MarkedSSet.{u}}
    {Y : SSet.{u}} {p : Y ⟶ (I : SSet.{u})} (hY : IsCartesianFibration p)
    (j : A ⟶ X) (hj : Mono j.hom) (f : X ⟶ natural p hY)
    (F : A ⊗ sharp.obj I ⟶ natural p hY) (b : X ⊗ sharp.obj I ⟶ sharp.obj I)
    (hFinal : (X ◁ markedFinalVertex 1) ≫ b = fst _ _ ≫ f ≫ naturalHom p hY)
    (hOver : F ≫ naturalHom p hY = (j ▷ sharp.obj I) ≫ b)
    (hAtFinal : (A ◁ markedFinalVertex 1) ≫ F = fst _ _ ≫ j ≫ f) :
    ∃ H : X ⊗ sharp.obj I ⟶ natural p hY,
      H ≫ naturalHom p hY = b ∧ (j ▷ sharp.obj I) ≫ H = F ∧
      (X ◁ markedFinalVertex 1) ≫ H = fst _ _ ≫ f := by
  let t := markedFinalVertex.{u} 1
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor MarkedSSet.{u}) j t
  have hw : (j ▷ flat.obj Δ[0]) ≫ fst X (flat.obj Δ[0]) ≫ f = (A ◁ t) ≫ F := by
    rw [hAtFinal, whiskerRight_fst_assoc]
  let a := P.isPushout.desc (fst _ _ ≫ f) F hw
  have sq : CommSq a P.ι (naturalHom p hY) b := ⟨by
    apply P.hom_ext
    · rw [← Category.assoc, P.isPushout.inl_desc, ← Category.assoc, P.inl_ι, Category.assoc]
      exact hFinal.symm
    · rw [← Category.assoc, P.isPushout.inr_desc, ← Category.assoc, P.inr_ι]
      exact hOver⟩
  have hp : markedAnodyne P.ι := (markedAnodyne_pushoutProduct_iff P).1
    ((markedAnodyne_pushoutProduct_comm).1
      (markedAnodyne_pushoutProduct (markedAnodyne_markedFinalVertex 1) ((cofibrations_iff j).2 hj)))
  obtain ⟨l⟩ := ((rlp_markedAnodyne_naturalHom hY) _ hp).sq_hasLift sq |>.exists_lift
  refine ⟨l.l, l.fac_right, ?_, ?_⟩
  · change ((curriedTensor MarkedSSet).map j).app (sharp.obj I) ≫ l.l = F
    rw [← P.inr_ι, Category.assoc, l.fac_left, P.isPushout.inr_desc]
  · change ((curriedTensor MarkedSSet).obj X).map t ≫ l.l = _
    rw [← P.inl_ι, Category.assoc, l.fac_left, P.isPushout.inl_desc]

private def intervalMeet : (I : SSet.{u}) ⊗ I ⟶ I :=
  HornPrism.retraction (⟨fun x ↦ min x.1 x.2, fun _ _ h ↦ min_le_min h.1 h.2⟩ :
    Fin 2 × Fin 2 →o Fin 2)

private theorem intervalFace_meet {X : SSet.{u}} (p : X ⟶ (I : SSet.{u})) (i : Fin 2) :
    IntervalCorrespondence.intervalFace X i ≫ (p ▷ I) ≫ intervalMeet = if i = 0 then color X 0 else p := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro k
  by_cases hi : i = 0
  · subst i
    rw [ite_eq_left rfl]
    change min (stdSimplex.asOrderHom (p.app d x) k) 0 = 0
    exact min_eq_right (Fin.zero_le _)
  · have hi' := (show ∀ j : Fin 2, j ≠ 0 → j = 1 by decide) i hi
    subst i
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    change min (stdSimplex.asOrderHom (p.app d x) k) 1 = stdSimplex.asOrderHom (p.app d x) k
    exact min_eq_left (Fin.le_last _)

private theorem colorMeet_whisker (X : SSet.{u}) (i : Fin 2) :
    (color X i ▷ I) ≫ intervalMeet = if i = 0 then color (X ⊗ I) 0 else snd X I := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, y⟩
  apply stdSimplex.ext
  intro k
  by_cases hi : i = 0
  · subst i
    rw [ite_eq_left rfl]
    change min 0 (stdSimplex.asOrderHom y k) = 0
    exact min_eq_left (Fin.zero_le _)
  · have hi' := (show ∀ j : Fin 2, j ≠ 0 → j = 1 by decide) i hi
    subst i
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    change min 1 (stdSimplex.asOrderHom y k) = stdSimplex.asOrderHom y k
    exact min_eq_right (Fin.le_last _)

open MarkedSSet in
private def markedAssociatedCylinder {C D : SSet.{u}} (M : IntervalCorrespondence C D)
    (hM : IsCartesianFibration M.projection) (g : D ⟶ C)
    (F : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion)
    (hF : ∀ y : D _⦋0⦌, IsCartesianEdge M.projection
      (IntervalCorrespondence.intervalEdge y ≫ F.hom)) :
    flat.obj D ⊗ sharp.obj I ⟶ natural M.projection hM where
  hom := F.hom
  map_mem {e} he := by
    change (I : SSet.{u}) ⟶ D ⊗ I at e
    obtain ⟨y, hy⟩ := he.1
    change SSet.const y = e ≫ fst D I at hy
    rcases intervalEdge_cases (e ≫ snd D I) with h₀ | h₁ | h₂
    · have hEdge : e = SSet.const y ≫ IntervalCorrespondence.intervalFace D 0 := by
        apply CartesianMonoidalCategory.hom_ext
        · simpa only [Category.assoc, lift_fst, Category.comp_id] using hy.symm
        · rw [Category.assoc, lift_snd, SSet.comp_const]
          exact h₀
      change IsCartesianEdge M.projection (e ≫ F.hom)
      rw [hEdge, Category.assoc, F.atSource, SSet.const_comp]
      exact hM.isCartesianEdge_const _

    · have hEdge : e = IntervalCorrespondence.intervalEdge y := by
        apply CartesianMonoidalCategory.hom_ext
        · exact hy.symm.trans (lift_fst _ _).symm
        · exact h₁.trans (lift_snd _ _).symm
      exact hEdge.symm ▸ hF y
    · have hEdge : e = SSet.const y ≫ IntervalCorrespondence.intervalFace D 1 := by
        apply CartesianMonoidalCategory.hom_ext
        · simpa only [Category.assoc, lift_fst, Category.comp_id] using hy.symm
        · rw [Category.assoc, lift_snd, SSet.comp_const]
          exact h₂
      change IsCartesianEdge M.projection (e ≫ F.hom)
      rw [hEdge, Category.assoc, F.atTarget, SSet.const_comp]
      exact hM.isCartesianEdge_const _

private theorem sourceInclusion_over {C D : SSet.{u}} (M : IntervalCorrespondence C D) :
    M.sourceInclusion ≫ M.projection = color C 0 := by
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  congr 1

private theorem targetInclusion_over {C D : SSet.{u}} (M : IntervalCorrespondence C D) :
    M.targetInclusion ≫ M.projection = color D 1 := by
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  congr 1

open MarkedSSet in
private theorem exists_markedContraction {C D : SSet.{u}} (M : IntervalCorrespondence C D)
    (hM : IsCartesianFibration M.projection) (g : D ⟶ C) (hG : M.IsAssociatedRight g)
    (hj : Mono (coprod.desc M.sourceInclusion M.targetInclusion)) :
    ∃ H : natural M.projection hM ⊗ sharp.obj I ⟶ natural M.projection hM,
      H.hom ≫ M.projection = (M.projection ▷ I) ≫ intervalMeet ∧
      (M.sourceInclusion ▷ I) ≫ H.hom = fst C I ≫ M.sourceInclusion ∧
      IntervalCorrespondence.intervalFace D 0 ≫ (M.targetInclusion ▷ I) ≫ H.hom =
        g ≫ M.sourceInclusion := by
  obtain ⟨F, hF⟩ := hG
  let X := natural M.projection hM
  let A := flat.obj (C ⨿ D)
  let J := sharp.obj (I : SSet.{u})
  let j : A ⟶ X := (flatHomEquiv _ _).symm (coprod.desc M.sourceInclusion M.targetInclusion)
  let l : flat.obj C ⟶ A := flat.map coprod.inl
  let r : flat.obj D ⟶ A := flat.map coprod.inr
  let hCoprod := mapIsColimitOfPreservesOfIsColimit flat (coprod.inl : C ⟶ C ⨿ D) coprod.inr
    (coprodIsCoprod C D)
  let hTensor := mapIsColimitOfPreservesOfIsColimit (tensorRight J) l r hCoprod
  let F₀ : flat.obj C ⊗ J ⟶ X := fst _ _ ≫ (flatHomEquiv _ _).symm M.sourceInclusion
  let F₁ : flat.obj D ⊗ J ⟶ X := markedAssociatedCylinder M hM g F hF
  let G : A ⊗ J ⟶ X := hTensor.desc (BinaryCofan.mk F₀ F₁)
  have hGl : (l ▷ J) ≫ G = F₀ := BinaryCofan.IsColimit.inl_desc hTensor _ _
  have hGr : (r ▷ J) ≫ G = F₁ := BinaryCofan.IsColimit.inr_desc hTensor _ _
  let base : X ⊗ J ⟶ J := (sharpHomEquiv _ _).symm ((M.projection ▷ I) ≫ intervalMeet)
  let t := markedFinalVertex.{u} 1
  have hFinal (K : SSet.{u}) : K ◁ t.hom = fst K (Δ[0] : SSet.{u}) ≫
      IntervalCorrespondence.intervalFace K 1 := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [whiskerLeft_snd, Category.assoc, lift_snd]
      exact stdSimplex.isTerminalObj₀.hom_ext (snd K Δ[0]) (fst K Δ[0] ≫ stdSimplex.isTerminalObj₀.from K)
        |> congrArg (· ≫ t.hom)
  have h₁ : (X ◁ t) ≫ base = fst X (flat.obj Δ[0]) ≫ 𝟙 X ≫ naturalHom M.projection hM := by
    apply MarkedSSet.hom_ext
    change (M.total ◁ t.hom) ≫ (M.projection ▷ I) ≫ intervalMeet =
      fst M.total (Δ[0] : SSet.{u}) ≫ 𝟙 M.total ≫ M.projection
    rw [hFinal, Category.assoc, intervalFace_meet, Category.id_comp,
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  have h₂ : G ≫ naturalHom M.projection hM = (j ▷ J) ≫ base := by
    apply BinaryCofan.IsColimit.hom_ext hTensor
    · change (l ▷ J) ≫ G ≫ naturalHom M.projection hM = (l ▷ J) ≫ (j ▷ J) ≫ base
      rw [← Category.assoc, hGl, ← comp_whiskerRight_assoc]
      apply MarkedSSet.hom_ext
      change (fst C I ≫ M.sourceInclusion) ≫ M.projection =
        ((coprod.inl ≫ coprod.desc M.sourceInclusion M.targetInclusion) ▷ I) ≫
          (M.projection ▷ I) ≫ intervalMeet
      rw [coprod.inl_desc, Category.assoc, ← comp_whiskerRight_assoc, sourceInclusion_over,
        colorMeet_whisker, ite_eq_left rfl, SSet.comp_const]
    · change (r ▷ J) ≫ G ≫ naturalHom M.projection hM = (r ▷ J) ≫ (j ▷ J) ≫ base
      rw [← Category.assoc, hGr, ← comp_whiskerRight_assoc]
      apply MarkedSSet.hom_ext
      change F.hom ≫ M.projection =
        ((coprod.inr ≫ coprod.desc M.sourceInclusion M.targetInclusion) ▷ I) ≫
          (M.projection ▷ I) ≫ intervalMeet
      rw [coprod.inr_desc, F.over, ← comp_whiskerRight_assoc, targetInclusion_over,
        colorMeet_whisker, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  have h₃ : (A ◁ t) ≫ G = fst A (flat.obj Δ[0]) ≫ j ≫ 𝟙 X := by
    rw [Category.comp_id]
    apply BinaryCofan.IsColimit.hom_ext
      (mapIsColimitOfPreservesOfIsColimit (tensorRight (flat.obj Δ[0])) l r hCoprod)
    · change (l ▷ flat.obj Δ[0]) ≫ (A ◁ t) ≫ G = (l ▷ flat.obj Δ[0]) ≫ fst A _ ≫ j
      rw [← whisker_exchange_assoc, hGl, whiskerRight_fst_assoc]
      apply MarkedSSet.hom_ext
      change (C ◁ t.hom) ≫ fst C I ≫ M.sourceInclusion = fst C Δ[0] ≫
        coprod.inl ≫ coprod.desc M.sourceInclusion M.targetInclusion
      rw [whiskerLeft_fst_assoc, coprod.inl_desc]
    · change (r ▷ flat.obj Δ[0]) ≫ (A ◁ t) ≫ G = (r ▷ flat.obj Δ[0]) ≫ fst A _ ≫ j
      rw [← whisker_exchange_assoc, hGr, whiskerRight_fst_assoc]
      apply MarkedSSet.hom_ext
      change (D ◁ t.hom) ≫ F.hom = fst D Δ[0] ≫
        coprod.inr ≫ coprod.desc M.sourceInclusion M.targetInclusion
      rw [hFinal, Category.assoc, F.atTarget, coprod.inr_desc]
  obtain ⟨H, hH, hG, _⟩ := exists_markedExtension_atFinal hM j hj (𝟙 X) G base h₁ h₂ h₃
  have hs := congrArg MarkedSSet.Hom.hom ((comp_whiskerRight_assoc l j J H).trans
    ((congrArg ((l ▷ J) ≫ ·) hG).trans hGl))
  change ((coprod.inl ≫ coprod.desc M.sourceInclusion M.targetInclusion) ▷ I) ≫
    H.hom = fst C I ≫ M.sourceInclusion at hs
  rw [coprod.inl_desc] at hs
  have ht := congrArg MarkedSSet.Hom.hom ((comp_whiskerRight_assoc r j J H).trans
    ((congrArg ((r ▷ J) ≫ ·) hG).trans hGr))
  change ((coprod.inr ≫ coprod.desc M.sourceInclusion M.targetInclusion) ▷ I) ≫ H.hom = F.hom at ht
  rw [coprod.inr_desc] at ht
  exact ⟨H, congrArg MarkedSSet.Hom.hom hH, hs, (congrArg (IntervalCorrespondence.intervalFace D 0 ≫ ·) ht).trans F.atSource⟩

private theorem correspondenceFiber_equivalence_of_trivialKan {X Y : SSet.{u}}
    {q : Y ⟶ (I : SSet.{u})} (r : X ⟶ Y) (hr : trivialKanFibrations r) (k : Fin 2) :
    categoricalEquivalences (baseChangeMap (r := r) (q := q) rfl
      (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u}) ⟶ I)) :=
  categoricalEquivalence_of_rlp_monomorphisms
    (by
      change SSet.modelCategoryQuillen.I.rlp r at hr
      rw [← SSet.rlp_monomorphisms] at hr
      exact (monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_baseChangeMap rfl _) hr)

private def liftToFiber {X K : SSet.{u}} (p : X ⟶ (I : SSet.{u}))
    (a : K ⟶ X) (k : Fin 2) (h : a ≫ p = color K k) : K ⟶ correspondenceFiber p k :=
  pullback.lift a (stdSimplex.isTerminalObj₀.from K) (h.trans (SSet.comp_const _ _).symm)

@[reassoc]
private theorem liftToFiber_fst {X K : SSet.{u}} (p : X ⟶ (I : SSet.{u}))
    (a : K ⟶ X) (k : Fin 2) (h : a ≫ p = color K k) :
    liftToFiber p a k h ≫ pullback.fst _ _ = a := pullback.lift_fst _ _ _

private def correspondenceLift {C D X : SSet.{u}} (M : IntervalCorrespondence C D)
    (r : X ⟶ M.total) (hr : trivialKanFibrations r) (c : C ⟶ X) (d : D ⟶ X)
    (hc : c ≫ r = M.sourceInclusion) (hd : d ≫ r = M.targetInclusion) :
    IntervalCorrespondence C D where
  total := X
  projection := r ≫ M.projection
  source := liftToFiber (r ≫ M.projection) c 0 (by rw [← Category.assoc, hc, sourceInclusion_over])
  target := liftToFiber (r ≫ M.projection) d 1 (by rw [← Category.assoc, hd, targetInclusion_over])
  sourceEquivalence := by
    apply categoricalEquivalences.of_postcomp _ _ (correspondenceFiber_equivalence_of_trivialKan r hr 0)
    have he : liftToFiber (r ≫ M.projection) c 0 (by rw [← Category.assoc, hc, sourceInclusion_over]) ≫
        baseChangeMap (r := r) (q := M.projection) rfl
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ I) = M.source := by
      apply pullback.hom_ext
      · rw [Category.assoc, baseChangeMap_fst, liftToFiber_fst_assoc, hc]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    exact he.symm ▸ M.sourceEquivalence
  targetEquivalence := by
    apply categoricalEquivalences.of_postcomp _ _ (correspondenceFiber_equivalence_of_trivialKan r hr 1)
    have he : liftToFiber (r ≫ M.projection) d 1 (by rw [← Category.assoc, hd, targetInclusion_over]) ≫
        baseChangeMap (r := r) (q := M.projection) rfl
          (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ I) = M.target := by
      apply pullback.hom_ext
      · rw [Category.assoc, baseChangeMap_fst, liftToFiber_fst_assoc, hd]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    exact he.symm ▸ M.targetEquivalence

private theorem isCartesianFibration_comp_trivialKan {X Y S : SSet.{u}}
    {r : X ⟶ Y} {p : Y ⟶ S} (hr : trivialKanFibrations r) (hp : IsCartesianFibration p) :
    IsCartesianFibration (r ≫ p) :=
  isCartesianFibration_comp ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge r).1
    (isRightFibration_of_trivialKanFibrations hr)).1 hp

/-- A categorical equivalence over the interval and under the two specified endpoint inclusions. -/
private structure Comparison {C D : SSet.{u}} (A B : IntervalCorrespondence C D) where
  hom : A.total ⟶ B.total
  over : hom ≫ B.projection = A.projection
  atSource : A.sourceInclusion ≫ hom = B.sourceInclusion
  atTarget : A.targetInclusion ≫ hom = B.targetInclusion
  equivalence : categoricalEquivalences hom

private def Comparison.comp {C D : SSet.{u}} {A B E : IntervalCorrespondence C D}
    (f : Comparison A B) (g : Comparison B E) : Comparison A E where
  hom := f.hom ≫ g.hom
  over := by rw [Category.assoc, g.over, f.over]
  atSource := by rw [← Category.assoc, f.atSource, g.atSource]
  atTarget := by rw [← Category.assoc, f.atTarget, g.atTarget]
  equivalence := categoricalEquivalences.comp_mem _ _ f.equivalence g.equivalence

private theorem exists_commonSpan {C D : SSet.{u}} {A B P : IntervalCorrespondence C D}
    (hA : IsCartesianFibration A.projection) (hB : IsCartesianFibration B.projection)
    (hP : IsCartesianFibration P.projection) (f : Comparison A P) (g : Comparison B P) :
    ∃ R : IntervalCorrespondence C D,
      IsCartesianFibration R.projection ∧ Nonempty (Comparison R A) ∧ Nonempty (Comparison R B) := by
  have hFibA : categoricalFibrations (f.hom ≫ P.projection) := f.over.symm ▸ hA.categoricalFibrations
  have hFibB : categoricalFibrations (g.hom ≫ P.projection) := g.over.symm ▸ hB.categoricalFibrations
  obtain ⟨V, a, r, v, ha, hae, hr, hav, hv⟩ :=
    exists_retractedFactorization f.hom P.projection hFibA f.equivalence
  obtain ⟨W, b, s, w, hb, hbe, hs, hbw, hw⟩ :=
    exists_retractedFactorization g.hom P.projection hFibB g.equivalence
  let X := pullback r s
  let n := pullback.fst r s ≫ r
  have hn : n = pullback.snd r s ≫ s := pullback.condition
  have hrv : trivialKanFibrations r :=
    show SSet.modelCategoryQuillen.I.rlp r from SSet.rlp_monomorphisms ▸ hr
  have hsv : trivialKanFibrations s :=
    show SSet.modelCategoryQuillen.I.rlp s from SSet.rlp_monomorphisms ▸ hs
  have h₀ : trivialKanFibrations (pullback.fst r s) :=
    trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback r s).flip hsv
  have h₁ : trivialKanFibrations (pullback.snd r s) :=
    trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback r s) hrv
  have hTriv : trivialKanFibrations n := trivialKanFibrations.comp_mem _ _ h₀ hrv
  let c : C ⟶ X := pullback.lift (A.sourceInclusion ≫ a) (B.sourceInclusion ≫ b) (by
    rw [Category.assoc, ha, f.atSource, Category.assoc, hb, g.atSource])
  let d : D ⟶ X := pullback.lift (A.targetInclusion ≫ a) (B.targetInclusion ≫ b) (by
    rw [Category.assoc, ha, f.atTarget, Category.assoc, hb, g.atTarget])
  have hc : c ≫ n = P.sourceInclusion := by
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, ha, f.atSource]
  have hd : d ≫ n = P.targetInclusion := by
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, ha, f.atTarget]
  let R := correspondenceLift P n hTriv c d hc hd
  have hcR : R.sourceInclusion = c := liftToFiber_fst (n ≫ P.projection) c 0
    (by rw [← Category.assoc, hc, sourceInclusion_over])
  have hdR : R.targetInclusion = d := liftToFiber_fst (n ≫ P.projection) d 1
    (by rw [← Category.assoc, hd, targetInclusion_over])
  refine ⟨R, isCartesianFibration_comp_trivialKan hTriv hP, ⟨?_⟩, ⟨?_⟩⟩
  · refine ⟨pullback.fst r s ≫ v, ?_, ?_, ?_, ?_⟩
    · change (pullback.fst r s ≫ v) ≫ A.projection = n ≫ P.projection
      rw [Category.assoc, ← f.over, hv]
      exact (Category.assoc _ _ _).symm
    · refine (congrArg (fun e : C ⟶ X ↦ e ≫ pullback.fst r s ≫ v) hcR).trans ?_
      rw [← Category.assoc, pullback.lift_fst, Category.assoc, hav, Category.comp_id]
    · refine (congrArg (fun e : D ⟶ X ↦ e ≫ pullback.fst r s ≫ v) hdR).trans ?_
      rw [← Category.assoc, pullback.lift_fst, Category.assoc, hav, Category.comp_id]
    · exact categoricalEquivalences.comp_mem _ _
        (categoricalEquivalence_of_rlp_monomorphisms
          (SSet.rlp_monomorphisms.symm ▸ (show SSet.modelCategoryQuillen.I.rlp _ from h₀)))
        (categoricalEquivalences.of_precomp a v hae (hav.symm ▸ categoricalEquivalences.id_mem _))
  · refine ⟨pullback.snd r s ≫ w, ?_, ?_, ?_, ?_⟩
    · change (pullback.snd r s ≫ w) ≫ B.projection = n ≫ P.projection
      rw [Category.assoc, ← g.over, hw]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ P.projection) hn.symm)
    · refine (congrArg (fun e : C ⟶ X ↦ e ≫ pullback.snd r s ≫ w) hcR).trans ?_
      rw [← Category.assoc, pullback.lift_snd, Category.assoc, hbw, Category.comp_id]
    · refine (congrArg (fun e : D ⟶ X ↦ e ≫ pullback.snd r s ≫ w) hdR).trans ?_
      rw [← Category.assoc, pullback.lift_snd, Category.assoc, hbw, Category.comp_id]
    · exact categoricalEquivalences.comp_mem _ _
        (categoricalEquivalence_of_rlp_monomorphisms
          (SSet.rlp_monomorphisms.symm ▸ (show SSet.modelCategoryQuillen.I.rlp _ from h₁)))
        (categoricalEquivalences.of_precomp b w hbe (hbw.symm ▸ categoricalEquivalences.id_mem _))

private theorem exists_monoEndpointReplacement {C D : SSet.{u}} (M : IntervalCorrespondence C D)
    (hM : IsCartesianFibration M.projection) :
    ∃ Q : IntervalCorrespondence C D, IsCartesianFibration Q.projection ∧
      Mono (coprod.desc Q.sourceInclusion Q.targetInclusion) ∧
      Nonempty (Comparison Q M) := by
  let F := factorizationData (monomorphisms SSet.{u}) trivialKanFibrations
    (coprod.desc M.sourceInclusion M.targetInclusion)
  let c := coprod.inl ≫ F.i
  let d := coprod.inr ≫ F.i
  have hc : c ≫ F.p = M.sourceInclusion := by
    rw [Category.assoc, F.fac, coprod.inl_desc]
  have hd : d ≫ F.p = M.targetInclusion := by
    rw [Category.assoc, F.fac, coprod.inr_desc]
  let Q := correspondenceLift M F.p F.hp c d hc hd
  have hcQ : Q.sourceInclusion = c := liftToFiber_fst (F.p ≫ M.projection) c 0
    (by rw [← Category.assoc, hc, sourceInclusion_over])
  have hdQ : Q.targetInclusion = d := liftToFiber_fst (F.p ≫ M.projection) d 1
    (by rw [← Category.assoc, hd, targetInclusion_over])
  have hj : coprod.desc Q.sourceInclusion Q.targetInclusion = F.i := by
    apply coprod.hom_ext
    · exact (coprod.inl_desc _ _).trans hcQ
    · exact (coprod.inr_desc _ _).trans hdQ
  refine ⟨Q, isCartesianFibration_comp_trivialKan F.hp hM, hj.symm ▸ F.hi, ⟨⟨F.p, rfl,
    (congrArg (fun x : C ⟶ F.Z ↦ x ≫ F.p) hcQ).trans hc,
    (congrArg (fun x : D ⟶ F.Z ↦ x ≫ F.p) hdQ).trans hd, ?_⟩⟩⟩
  exact categoricalEquivalence_of_rlp_monomorphisms
    (SSet.rlp_monomorphisms.symm ▸ (show SSet.modelCategoryQuillen.I.rlp F.p from F.hp))

@[reassoc]
private theorem intervalFace_natural {A B : SSet.{u}} (a : A ⟶ B) (i : Fin 2) :
    IntervalCorrespondence.intervalFace A i ≫ (a ▷ I) = a ≫ IntervalCorrespondence.intervalFace B i := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [SSet.comp_const]

private theorem endpointFiberProjection_over {X : SSet.{u}} (p : X ⟶ (I : SSet.{u})) (i : Fin 2) :
    pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ I) ≫ p =
      color (correspondenceFiber p i) i := by
  rw [pullback.condition, SSet.comp_const]

private def coloredFiberIso {X : SSet.{u}} (p : X ⟶ (I : SSet.{u})) :
    (colored (Over.mk p) : SSet.{u}) ≅ correspondenceFiber p 1 := by
  let e := stdSimplex.faceSingletonIso.{u} (1 : Fin 2)
  let j : (Δ[0] : SSet.{u}) ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  have he : e.hom ≫ final.ι = j :=
    stdSimplex.faceSingletonIso_one_hom_comp_ι_eq_δ.trans stdSimplex.δ_zero_eq_const
  have hi : e.inv ≫ j = final.ι := by rw [← he, Iso.inv_hom_id_assoc]
  let f : pullback p final.ι ⟶ pullback p j := pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ e.inv) (by rw [Category.assoc, hi, pullback.condition])
  let g : pullback p j ⟶ pullback p final.ι := pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ e.hom) (by rw [Category.assoc, he, pullback.condition])
  refine final.preimageIsoPullback p ≪≫ ⟨f, g, ?_, ?_⟩
  · apply pullback.hom_ext <;> simp [f, g]
  · apply pullback.hom_ext
    · change (g ≫ f) ≫ pullback.fst p j = pullback.fst p j
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

@[reassoc]
private theorem coloredFiberIso_hom_fst {X : SSet.{u}} (p : X ⟶ (I : SSet.{u})) :
    (coloredFiberIso p).hom ≫ pullback.fst _ _ = (colored (Over.mk p)).ι := by
  dsimp only [coloredFiberIso, Iso.trans_hom]
  rw [Category.assoc, pullback.lift_fst, final.preimageIsoPullback_hom_fst]
  rfl

private def coproductAppColimit (A B : SSet.{u}) (d : SimplexCategoryᵒᵖ) :
    IsColimit (BinaryCofan.mk ((coprod.inl : A ⟶ A ⨿ B).app d) ((coprod.inr : B ⟶ A ⨿ B).app d)) :=
  mapIsColimitOfPreservesOfIsColimit ((evaluation _ (Type u)).obj d) _ _ (coprodIsCoprod A B)

private theorem hasMonoFiberComparisons {C D : SSet.{u}} (M : IntervalCorrespondence C D)
    (h : Mono (coprod.desc M.sourceInclusion M.targetInclusion)) :
    Mono M.source ∧ Mono M.target := by
  have h₀ : Mono M.sourceInclusion := by
    rw [← coprod.inl_desc M.sourceInclusion M.targetInclusion]
    have : Mono (coprod.inl : C ⟶ C ⨿ D) := (NatTrans.mono_iff_mono_app _).2 fun n ↦
      (mono_iff_injective _).2 ((Types.binaryCofan_isColimit_iff _).1 ⟨coproductAppColimit C D n⟩).1
    infer_instance
  have h₁ : Mono M.targetInclusion := by
    rw [← coprod.inr_desc M.sourceInclusion M.targetInclusion]
    have : Mono (coprod.inr : D ⟶ C ⨿ D) := (NatTrans.mono_iff_mono_app _).2 fun n ↦
      (mono_iff_injective _).2 ((Types.binaryCofan_isColimit_iff _).1 ⟨coproductAppColimit C D n⟩).2.1
    infer_instance
  exact ⟨mono_of_mono M.source (pullback.fst _ _), mono_of_mono M.target (pullback.fst _ _)⟩

private theorem exists_strictFiberRetractions {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (M : IntervalCorrespondence C D) (h : Mono (coprod.desc M.sourceInclusion M.targetInclusion)) :
    ∃ (c : correspondenceFiber M.projection 0 ⟶ C) (d : correspondenceFiber M.projection 1 ⟶ D),
      M.source ≫ c = 𝟙 C ∧ M.target ≫ d = 𝟙 D := by
  obtain ⟨h₀, h₁⟩ := hasMonoFiberComparisons M h
  obtain ⟨c, hc⟩ := LeanFormalizations.Quasicategories.extends_of_mono_categoricalEquivalence
    M.source M.sourceEquivalence (𝟙 C)
  obtain ⟨d, hd⟩ := LeanFormalizations.Quasicategories.extends_of_mono_categoricalEquivalence
    M.target M.targetEquivalence (𝟙 D)
  exact ⟨c, d, hc, hd⟩

private theorem mono_endpointFibers {X : SSet.{u}} (p : X ⟶ (I : SSet.{u})) :
    Mono (coprod.desc
      (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ I))
      (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ I))) := by
  let F := correspondenceFiber p 0
  let G := correspondenceFiber p 1
  let a : F ⟶ X := pullback.fst _ _
  let b : G ⟶ X := pullback.fst _ _
  have hMono (i : Fin 2) : Mono (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ I) :=
    stdSimplex.isTerminalObj₀.mono_from _
  have ha : Mono a := haveI := hMono 0; inferInstanceAs (Mono (pullback.fst _ _))
  have hb : Mono b := haveI := hMono 1; inferInstanceAs (Mono (pullback.fst _ _))
  change Mono (coprod.desc a b)
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  apply (mono_iff_injective _).2
  obtain ⟨_, _, hSplit⟩ := (Types.binaryCofan_isColimit_iff _).1 ⟨coproductAppColimit F G d⟩
  have hCover (z : (F ⨿ G).obj d) : (∃ x, (coprod.inl : F ⟶ F ⨿ G).app d x = z) ∨
      (∃ y, (coprod.inr : G ⟶ F ⨿ G).app d y = z) := by
    change z ∈ Set.range ((coprod.inl : F ⟶ F ⨿ G).app d) ∪ Set.range ((coprod.inr : G ⟶ F ⨿ G).app d)
    have he := hSplit.sup_eq_top
    change Set.range ((coprod.inl : F ⟶ F ⨿ G).app d) ∪
      Set.range ((coprod.inr : G ⟶ F ⨿ G).app d) = Set.univ at he
    rw [he]
    trivial
  have hl (x : F.obj d) : (coprod.desc a b).app d ((coprod.inl : F ⟶ F ⨿ G).app d x) = a.app d x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inl_desc a b) d) x
  have hr (y : G.obj d) : (coprod.desc a b).app d ((coprod.inr : G ⟶ F ⨿ G).app d y) = b.app d y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inr_desc a b) d) y
  have hneq (x : F.obj d) (y : G.obj d) : a.app d x ≠ b.app d y := by
    intro h
    have hp₀ := ConcreteCategory.congr_hom (NatTrans.congr_app (endpointFiberProjection_over p 0) d) x
    have hp₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (endpointFiberProjection_over p 1) d) y
    have e : (color F 0).app d x = (color G 1).app d y :=
      hp₀.symm.trans ((congrArg (p.app d) h).trans hp₁)
    exact (by decide : (0 : Fin 2) ≠ 1)
      (congrArg (fun z : (I : SSet.{u}).obj d ↦ stdSimplex.asOrderHom z 0) e)
  intro x y hxy
  rcases hCover x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases hCover y with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [hl, hl] at hxy
    exact congrArg ((coprod.inl : F ⟶ F ⨿ G).app d)
      ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 ha d) hxy)
  · exact (hneq _ _ ((hl _).symm.trans (hxy.trans (hr _)))).elim
  · exact (hneq _ _ ((hl _).symm.trans (hxy.symm.trans (hr _)))).elim
  · rw [hr, hr] at hxy
    exact congrArg ((coprod.inr : G ⟶ F ⨿ G).app d)
      ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hb d) hxy)

private abbrev cohFace (X : SSet.{u}) (x : coherentIso.{u} _⦋0⦌) : X ⟶ X ⊗ coherentIso.{u} :=
  lift (𝟙 X) (SSet.const x)

@[reassoc]
private theorem cohFace_natural {X Y : SSet.{u}} (a : X ⟶ Y) (x : coherentIso.{u} _⦋0⦌) :
    cohFace X x ≫ (a ▷ coherentIso.{u}) = a ≫ cohFace Y x := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [SSet.comp_const]

private abbrev InvertibleEdge {X : SSet.{u}} (e : (I : SSet.{u}) ⟶ X) : Prop :=
  Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct

private theorem InvertibleEdge.comp {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {e : (I : SSet.{u}) ⟶ X} (he : InvertibleEdge e) (f : X ⟶ Y) : InvertibleEdge (e ≫ f) := by
  obtain ⟨t, ht⟩ := (LeanFormalizations.Quasicategories.nonempty_invStruct_iff_exists_coherentIso_extension e).1 he
  exact (LeanFormalizations.Quasicategories.nonempty_invStruct_iff_exists_coherentIso_extension _).2
    ⟨t ≫ f, by rw [← Category.assoc, ht]⟩

private theorem InvertibleEdge.of_coherentHomotopy {X Y : SSet.{u}} [Y.Quasicategory]
    (e : (I : SSet.{u}) ⟶ X) (H : X ⊗ coherentIso.{u} ⟶ Y)
    (h : InvertibleEdge (e ≫ cohFace X coherentIso.x₀ ≫ H)) :
    InvertibleEdge (e ≫ cohFace X coherentIso.x₁ ≫ H) := by
  let j : (I : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  let : Mono j := anodyneExtensions_le_monomorphisms j
    LeanFormalizations.Quasicategories.anodyneExtensions_coherentIso_forwardEdge
  obtain ⟨t, ht⟩ := (LeanFormalizations.Quasicategories.nonempty_invStruct_iff_exists_coherentIso_extension _).1 h
  have ht' : cohFace I coherentIso.x₀ ≫ (e ▷ coherentIso.{u}) ≫ H = j ≫ t := by
    rw [← Category.assoc, cohFace_natural, Category.assoc, ht]
  obtain ⟨K, _, hK⟩ := LeanFormalizations.Quasicategories.exists_coherentCylinder_extension_of_mono
    j t ((e ▷ coherentIso.{u}) ≫ H) ht'
  apply (LeanFormalizations.Quasicategories.nonempty_invStruct_iff_exists_coherentIso_extension _).2
  refine ⟨cohFace coherentIso.{u} coherentIso.x₁ ≫ K, ?_⟩
  rw [← Category.assoc, ← cohFace_natural, Category.assoc, hK, ← Category.assoc,
    cohFace_natural, Category.assoc]

private theorem exists_correctedCoordinate {C D : SSet.{u}} [C.Quasicategory]
    (M : IntervalCorrespondence C D) [Mono M.target] (g : D ⟶ C)
    (a : M.total ⟶ C) (d : correspondenceFiber M.projection 1 ⟶ D)
    (ha : M.targetInclusion ≫ a = g) (hd : M.target ≫ d = 𝟙 D) :
    ∃ (a' : M.total ⟶ C), M.sourceInclusion ≫ a' = M.sourceInclusion ≫ a ∧
      pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ I) ≫ a' =
        d ≫ g ∧ ∀ e : (I : SSet.{u}) ⟶ M.total, InvertibleEdge (e ≫ a) → InvertibleEdge (e ≫ a') := by
  let X₀ := correspondenceFiber M.projection 0
  let X₁ := correspondenceFiber M.projection 1
  let j₀ : X₀ ⟶ M.total := pullback.fst _ _
  let j₁ : X₁ ⟶ M.total := pullback.fst _ _
  let j := coprod.desc j₀ j₁
  let : Mono j := mono_endpointFibers M.projection
  have hw : M.target ≫ j₁ ≫ a = M.target ≫ d ≫ g := by
    rw [← Category.assoc, ← Category.assoc, hd, Category.id_comp]
    exact ha
  obtain ⟨H, hH₀, hH₁, _⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentHomotopy_relative_of_categoricalAnodyneExtension
      ⟨inferInstance, M.targetEquivalence⟩ hw
  let P := mapIsColimitOfPreservesOfIsColimit (tensorRight coherentIso.{u})
    (coprod.inl : X₀ ⟶ X₀ ⨿ X₁) (coprod.inr : X₁ ⟶ X₀ ⨿ X₁) (coprodIsCoprod X₀ X₁)
  let K : (X₀ ⨿ X₁) ⊗ coherentIso.{u} ⟶ C := P.desc (BinaryCofan.mk (fst _ _ ≫ j₀ ≫ a) H)
  have hK₀ : (coprod.inl ▷ coherentIso.{u}) ≫ K = fst X₀ _ ≫ j₀ ≫ a :=
    BinaryCofan.IsColimit.inl_desc P _ _
  have hK₁ : (coprod.inr ▷ coherentIso.{u}) ≫ K = H := BinaryCofan.IsColimit.inr_desc P _ _
  have hK : cohFace (X₀ ⨿ X₁) coherentIso.x₀ ≫ K = j ≫ a := by
    apply coprod.hom_ext
    · rw [← cohFace_natural_assoc, hK₀, lift_fst_assoc, Category.id_comp, coprod.inl_desc_assoc]
    · rw [← cohFace_natural_assoc, hK₁, hH₀, coprod.inr_desc_assoc]
  obtain ⟨L, hL₀, hL⟩ := LeanFormalizations.Quasicategories.exists_coherentCylinder_extension_of_mono j a K hK
  let a' := cohFace M.total coherentIso.x₁ ≫ L
  have h₀ : j₀ ≫ a' = j₀ ≫ a := by
    change j₀ ≫ cohFace M.total coherentIso.x₁ ≫ L = _
    rw [← coprod.inl_desc j₀ j₁, ← cohFace_natural_assoc, comp_whiskerRight_assoc,
      hL, hK₀, lift_fst_assoc, Category.id_comp, coprod.inl_desc]
  have h₁ : j₁ ≫ a' = d ≫ g := by
    change j₁ ≫ cohFace M.total coherentIso.x₁ ≫ L = _
    rw [← coprod.inr_desc j₀ j₁, ← cohFace_natural_assoc, comp_whiskerRight_assoc, hL, hK₁, hH₁]
  refine ⟨a', ?_, h₁, ?_⟩
  · change (M.source ≫ j₀) ≫ a' = (M.source ≫ j₀) ≫ a
    simp only [Category.assoc, h₀]
  · intro e he
    apply InvertibleEdge.of_coherentHomotopy e L
    rwa [hL₀]

open MarkedSSet in
private theorem exists_contractedCoordinate {C D : SSet.{u}} [C.Quasicategory]
    (M : IntervalCorrespondence C D) (hM : IsCartesianFibration M.projection)
    (g : D ⟶ C) (hG : M.IsAssociatedRight g)
    (hj : Mono (coprod.desc M.sourceInclusion M.targetInclusion))
    (r : correspondenceFiber M.projection 0 ⟶ C) (hr : M.source ≫ r = 𝟙 C) :
    ∃ a : M.total ⟶ C, M.sourceInclusion ≫ a = 𝟙 C ∧ M.targetInclusion ≫ a = g ∧
      ∀ e : (I : SSet.{u}) ⟶ M.total, IsCartesianEdge M.projection e → InvertibleEdge (e ≫ a) := by
  obtain ⟨H, hH, h₀, h₁⟩ := exists_markedContraction M hM g hG hj
  let Hₛ : M.total ⊗ I ⟶ M.total := H.hom
  change Hₛ ≫ M.projection = _ at hH
  change (M.sourceInclusion ▷ I) ≫ Hₛ = _ at h₀
  change IntervalCorrespondence.intervalFace D 0 ≫ (M.targetInclusion ▷ I) ≫ Hₛ = _ at h₁
  let t : M.total ⟶ M.total := IntervalCorrespondence.intervalFace M.total 0 ≫ Hₛ
  have ht : t ≫ M.projection = color M.total 0 := by
    change (IntervalCorrespondence.intervalFace M.total 0 ≫ Hₛ) ≫ M.projection = _
    rw [Category.assoc, hH, intervalFace_meet, ite_eq_left rfl]
  let a := liftToFiber M.projection t 0 ht
  have ha : a ≫ pullback.fst _ _ = t := liftToFiber_fst M.projection t 0 ht
  have hSource : M.sourceInclusion ≫ a = M.source := by
    apply pullback.hom_ext
    · rw [Category.assoc, ha]
      change M.sourceInclusion ≫ IntervalCorrespondence.intervalFace M.total 0 ≫ Hₛ = _
      rw [← intervalFace_natural_assoc, h₀, lift_fst_assoc, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have ha₁ : M.targetInclusion ≫ a = g ≫ M.source := by
    apply pullback.hom_ext
    · rw [Category.assoc, ha, Category.assoc]
      change M.targetInclusion ≫ IntervalCorrespondence.intervalFace M.total 0 ≫ Hₛ = _
      rw [← intervalFace_natural_assoc, h₁]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨a ≫ r, by rw [← Category.assoc, hSource, hr],
    by rw [← Category.assoc, ha₁, Category.assoc, hr, Category.comp_id], ?_⟩
  intro e he
  have hm : e ≫ IntervalCorrespondence.intervalFace M.total 0 ∈
      (natural M.projection hM ⊗ sharp.obj I).marked := by
    apply (mem_tensorObj_marked_iff _ _ _).2
    refine ⟨?_, trivial⟩
    change IsCartesianEdge M.projection ((e ≫ IntervalCorrespondence.intervalFace M.total 0) ≫ fst M.total I)
    rwa [Category.assoc, lift_fst, Category.comp_id]
  have hCart : IsCartesianEdge M.projection (e ≫ t) := by
    change IsCartesianEdge M.projection (e ≫ IntervalCorrespondence.intervalFace M.total 0 ≫ Hₛ)
    rw [← Category.assoc]
    exact H.map_mem hm
  let j : (Δ[0] : SSet.{u}) ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let p₀ := pullback.snd M.projection j
  have hp₀ := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback M.projection j) hM
  let : InnerFibration p₀ := hp₀.1
  let : (correspondenceFiber M.projection 0).Quasicategory := quasicategory_of_innerFibration p₀
  have hFiber : IsCartesianEdge p₀ (e ≫ a) := by
    apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback M.projection j)
    rwa [Category.assoc, ha]
  have hInv : InvertibleEdge (e ≫ a) := by
    let E := Edge.mk' (SSet.yonedaEquiv (e ≫ a))
    apply (isIso_homMk_iff_nonempty_invStruct E).1
    apply (isCartesianEdge_iff_isIso_homMk_of_isTerminal p₀ stdSimplex.isTerminalObj₀ E).1
    simpa only [E, Edge.mk'_edge, Equiv.symm_apply_apply] using hFiber
  rw [← Category.assoc]
  exact hInv.comp r

private theorem invertibleEdge_const {X : SSet.{u}} (x : X _⦋0⦌) :
    InvertibleEdge (SSet.const (X := I) x) := by
  refine ⟨(Edge.InvStruct.invStructId x).ofEq ?_⟩
  rw [Edge.mk'_edge, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
    stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]

private theorem invertibleEdge_of_cartesian_const {X : SSet.{u}} (p : X ⟶ (I : SSet.{u}))
    (hp : IsCartesianFibration p) (e : (I : SSet.{u}) ⟶ X) (he : IsCartesianEdge p e)
    (i : Fin 2) (h : e ≫ p = color I i) : InvertibleEdge e := by
  let : InnerFibration p := hp.1
  let : X.Quasicategory := quasicategory_of_innerFibration p
  let E := Edge.mk' (SSet.yonedaEquiv e)
  apply (isIso_homMk_iff_nonempty_invStruct E).1
  apply (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p E).2
  refine ⟨?_, ?_⟩
  · simpa only [E, Edge.mk'_edge, Equiv.symm_apply_apply] using he
  · apply (isIso_homMk_iff_nonempty_invStruct (E.map p)).2
    have hEdge : (E.map p).edge = SSet.yonedaEquiv (color I i) := by
      rw [← h, SSet.yonedaEquiv_comp, Edge.map_edge]
      rfl
    obtain ⟨inv⟩ := invertibleEdge_const (stdSimplex.obj₀Equiv.symm i)
    exact ⟨inv.ofEq ((Edge.mk'_edge _).trans hEdge.symm)⟩

private theorem isCartesianEdge_of_invertibleEdge_interval {X : SSet.{u}}
    (p : X ⟶ (I : SSet.{u})) (hp : IsCartesianFibration p) (e : (I : SSet.{u}) ⟶ X)
    (he : InvertibleEdge e) : IsCartesianEdge p e := by
  let : InnerFibration p := hp.1
  let : X.Quasicategory := quasicategory_of_innerFibration p
  let E := Edge.mk' (SSet.yonedaEquiv e)
  have heIso := (isIso_homMk_iff_nonempty_invStruct E).2 he
  have hCart := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p E).1 heIso).1
  simpa only [E, Edge.mk'_edge, Equiv.symm_apply_apply] using hCart

private theorem categoricalEquivalence_of_baseChangeMap_eq {X Y S Z : SSet.{u}}
    {f : X ⟶ Y} {p : X ⟶ S} {q : Y ⟶ S} (h : f ≫ q = p) (z : Z ⟶ S)
    (he : categoricalEquivalences (baseChangeMap h z)) :
    categoricalEquivalences (baseChangeMap (r := f) (q := q) rfl z) := by
  subst p
  exact he

private theorem categoricalEquivalence_of_endpoint_comparison {C D : SSet.{u}}
    (M N : IntervalCorrespondence C D) (hM : IsCartesianFibration M.projection)
    (hN : IsCartesianFibration N.projection) (f : M.total ⟶ N.total)
    (hf : f ≫ N.projection = M.projection)
    (h₀ : M.sourceInclusion ≫ f = N.sourceInclusion)
    (h₁ : M.targetInclusion ≫ f = N.targetInclusion)
    (hEdge : ∀ e : (I : SSet.{u}) ⟶ M.total, IsCartesianEdge M.projection e →
      IsCartesianEdge N.projection (e ≫ f)) : categoricalEquivalences f := by
  apply SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
  apply categoricalEquivalence_of_cartesianFibration_vertexFibers f N.projection
    (hf.symm ▸ hM) hN (fun e he ↦ hEdge e (hf ▸ he))
  intro z
  have vz : z = stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv z) := (Equiv.symm_apply_apply _ _).symm
  rw [vz, SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
  let z' := stdSimplex.obj₀Equiv z
  change categoricalEquivalences (baseChangeMap (p := f ≫ N.projection) rfl
    (SSet.const (stdSimplex.obj₀Equiv.symm z') : (Δ[0] : SSet.{u}) ⟶ I))
  have hAt (i : Fin 2) : categoricalEquivalences (baseChangeMap hf
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ I)) := by
    fin_cases i
    · apply categoricalEquivalences.of_precomp M.source _ M.sourceEquivalence
      have he : M.source ≫ baseChangeMap hf (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
          (Δ[0] : SSet.{u}) ⟶ I) = N.source := by
        apply pullback.hom_ext
        · rw [Category.assoc, baseChangeMap_fst, ← Category.assoc]
          exact h₀
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      exact he.symm ▸ N.sourceEquivalence
    · apply categoricalEquivalences.of_precomp M.target _ M.targetEquivalence
      have he : M.target ≫ baseChangeMap hf (SSet.const (stdSimplex.obj₀Equiv.symm 1) :
          (Δ[0] : SSet.{u}) ⟶ I) = N.target := by
        apply pullback.hom_ext
        · rw [Category.assoc, baseChangeMap_fst, ← Category.assoc]
          exact h₁
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      exact he.symm ▸ N.targetEquivalence
  exact categoricalEquivalence_of_baseChangeMap_eq hf _ (hAt z')

private theorem exists_comparisonToModel {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (M : IntervalCorrespondence C D) (hM : IsCartesianFibration M.projection)
    (g : D ⟶ C) (hG : M.IsAssociatedRight g)
    (hj : Mono (coprod.desc M.sourceInclusion M.targetInclusion)) :
    Nonempty (Comparison M (correspondence g)) := by
  obtain ⟨c, d, hc, hd⟩ := exists_strictFiberRetractions M hj
  have : Mono M.target := (hasMonoFiberComparisons M hj).2
  obtain ⟨a, ha₀, ha₁, haCart⟩ := exists_contractedCoordinate M hM g hG hj c hc
  obtain ⟨r, hr₀, hr₁, hrCart⟩ := exists_correctedCoordinate M g a d ha₁ hd
  let X := Over.mk M.projection
  let L : (colored X : SSet.{u}) ⟶ D := (coloredFiberIso M.projection).hom ≫ d
  have hL : L ≫ g = (colored X).ι ≫ r := by
    change ((coloredFiberIso M.projection).hom ≫ d) ≫ g = _
    rw [Category.assoc, ← hr₁, coloredFiberIso_hom_fst_assoc]
  let F := (probeEquiv g X).symm ⟨r, L, hL.symm⟩
  have hBase : (probeEquiv g _ F).base = r := congrArg Probe.base (Equiv.apply_symm_apply _ _)
  have hLabel : (probeEquiv g _ F).label = L := congrArg Probe.label (Equiv.apply_symm_apply _ _)
  let j₀ : constantProbe C 0 ⟶ X := Over.homMk M.sourceInclusion (sourceInclusion_over M)
  let j₁ : constantProbe D 1 ⟶ X := Over.homMk M.targetInclusion (targetInclusion_over M)
  have hSource : j₀ ≫ F = sourceOver g := by
    apply (probeEquiv g _).injective
    apply (zeroProbe g C).injective
    change (probeEquiv g _ (j₀ ≫ F)).base = (probeEquiv g _ (sourceOver g)).base
    rw [probeEquiv_precomp_base, hBase, probeEquiv_sourceOver]
    exact hr₀.trans ha₀
  have hTarget : j₁ ≫ F = targetOver g := by
    apply (probeEquiv g _).injective
    apply (oneProbe g D).injective
    rw [probeEquiv_targetOver, Equiv.apply_symm_apply]
    change (coloredTop (colored_one D)).inv ≫ (probeEquiv g _ (j₁ ≫ F)).label = 𝟙 D
    rw [probeEquiv_precomp_label, hLabel]
    have hFib : coloredMap j₁ ≫ (coloredFiberIso M.projection).hom =
        (colored (constantProbe D 1)).ι ≫ M.target := by
      apply pullback.hom_ext
      · rw [Category.assoc, coloredFiberIso_hom_fst, coloredMap_ι, Category.assoc]
        rfl
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    change (coloredTop (colored_one D)).inv ≫ coloredMap j₁ ≫ (coloredFiberIso M.projection).hom ≫ d = 𝟙 D
    rw [← Category.assoc (coloredMap j₁), hFib, Category.assoc, hd]
    exact (congrArg ((coloredTop (colored_one D)).inv ≫ ·) (Category.comp_id _)).trans
      (by
        rw [← coloredTop_hom (colored_one D), Iso.inv_hom_id]
        rfl)
  have hf : F.left ≫ (correspondence g).projection = M.projection := Over.w F
  have hf₀ : M.sourceInclusion ≫ F.left = (correspondence g).sourceInclusion :=
    congrArg Over.Hom.left hSource
  have hf₁ : M.targetInclusion ≫ F.left = (correspondence g).targetInclusion :=
    congrArg Over.Hom.left hTarget
  have hCart := isCartesianFibration_correspondence g
  let : InnerFibration M.projection := hM.1
  let : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
  let : InnerFibration (correspondence g).projection := hCart.1
  let : InnerFibration (totalOver g).hom := (isCartesianFibration_totalOver g).1
  let : (totalOver g).left.Quasicategory := quasicategory_of_innerFibration (totalOver g).hom
  refine ⟨⟨F.left, hf, hf₀, hf₁,
    categoricalEquivalence_of_endpoint_comparison M (correspondence g) hM hCart _ hf hf₀ hf₁ ?_⟩⟩
  intro e he
  rcases intervalEdge_cases (e ≫ M.projection) with h₀ | h | h₁
  · apply isCartesianEdge_of_invertibleEdge_interval _ hCart
    exact (invertibleEdge_of_cartesian_const M.projection hM e he 0 h₀).comp F.left
  · let e' : Over.mk (𝟙 (I : SSet.{u})) ⟶ X := Over.homMk e h
    change IsCartesianEdge (totalOver g).hom (e' ≫ F).left
    apply isCartesianEdge_of_base_invStruct g (e' ≫ F)
    rw [probeEquiv_precomp_base, hBase]
    exact hrCart e (haCart e he)
  · apply isCartesianEdge_of_invertibleEdge_interval _ hCart
    exact (invertibleEdge_of_cartesian_const M.projection hM e he 1 h₁).comp F.left

/-- **HTT Proposition 5.2.1.3(3).** Two Cartesian interval correspondences associated to the same
functor admit a common Cartesian correspondence mapping to each by a categorical equivalence over
the interval and under the specified endpoint diagrams. -/
theorem exists_commonCartesianIntervalCorrespondence {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (M₀ M₁ : IntervalCorrespondence C D) (g : D ⟶ C)
    (h₀ : IsCartesianFibration M₀.projection) (h₁ : IsCartesianFibration M₁.projection)
    (hg₀ : M₀.IsAssociatedRight g) (hg₁ : M₁.IsAssociatedRight g) :
    ∃ (M : IntervalCorrespondence C D) (s₀ : M.total ⟶ M₀.total) (s₁ : M.total ⟶ M₁.total),
      IsCartesianFibration M.projection ∧ M.IsAssociatedRight g ∧
      categoricalEquivalences s₀ ∧ categoricalEquivalences s₁ ∧
      s₀ ≫ M₀.projection = M.projection ∧ s₁ ≫ M₁.projection = M.projection ∧
      M.sourceInclusion ≫ s₀ = M₀.sourceInclusion ∧ M.sourceInclusion ≫ s₁ = M₁.sourceInclusion ∧
      M.targetInclusion ≫ s₀ = M₀.targetInclusion ∧ M.targetInclusion ≫ s₁ = M₁.targetInclusion := by
  obtain ⟨Q₀, hQ₀, hMono₀, ⟨e₀⟩⟩ := exists_monoEndpointReplacement M₀ h₀
  obtain ⟨Q₁, hQ₁, hMono₁, ⟨e₁⟩⟩ := exists_monoEndpointReplacement M₁ h₁
  have hgQ₀ := (isAssociatedRight_iff_of_equivalence Q₀ M₀ e₀.hom g e₀.over e₀.atSource
    e₀.atTarget e₀.equivalence hQ₀ h₀).2 hg₀
  have hgQ₁ := (isAssociatedRight_iff_of_equivalence Q₁ M₁ e₁.hom g e₁.over e₁.atSource
    e₁.atTarget e₁.equivalence hQ₁ h₁).2 hg₁
  obtain ⟨f₀⟩ := exists_comparisonToModel Q₀ hQ₀ g hgQ₀ hMono₀
  obtain ⟨f₁⟩ := exists_comparisonToModel Q₁ hQ₁ g hgQ₁ hMono₁
  obtain ⟨M, hM, ⟨u₀⟩, ⟨u₁⟩⟩ := exists_commonSpan hQ₀ hQ₁ (isCartesianFibration_correspondence g) f₀ f₁
  let s₀ := u₀.comp e₀
  let s₁ := u₁.comp e₁
  have hgM := (isAssociatedRight_iff_of_equivalence M M₀ s₀.hom g s₀.over s₀.atSource
    s₀.atTarget s₀.equivalence hM h₀).2 hg₀
  exact ⟨M, s₀.hom, s₁.hom, hM, hgM, s₀.equivalence, s₁.equivalence,
    s₀.over, s₁.over, s₀.atSource, s₁.atSource, s₀.atTarget, s₁.atTarget⟩

end

end HigherToposTheory.CartesianIntervalCorrespondence
