module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusProjectionYoneda

import HigherToposTheory.Chapter7.HomotopyCategorySheaves
import HigherToposTheory.Chapter7.SieveSubobjects
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import all HigherToposTheory.Chapter2.NCategories
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusUnitPointwise
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusProjectionYoneda
import all HigherToposTheory.Chapter6.SheafPlusUnit
import all HigherToposTheory.Chapter6.YonedaPointClasses

/-!
# The plus unit factors through `i†`

[HTT Remark 6.2.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=600) (April 2017,
printed p. 582): for every Grothendieck topology `J` on a small ∞-category `C` and every covering
monomorphism `i : U_R ⟶ j(c)`, the plus unit `u_{j(c)} : j(c) ⟶ j(c)†` factors through
`i† : U_R† ⟶ j(c)†` in the homotopy category of `P(C)`.

`CoveringSievePlus.plusUnitFactors_of_factorization` (`PlusProjectionYoneda`) reduces this to a
factorization in the homotopy category of `P(C⁺)`. Here that factorization is proved with `T = R`
(`CoveringSievePlus.factorization_coverFiber`):

1. `e^*(i)` is a monomorphism of `P(C⁺)`, since restriction of presheaves is left exact
   (`HomotopyCategorySheaves.isMonomorphism_restrict`).
2. A map factors through a monomorphism of presheaves once its composites with all maps from
   representables do (`SieveSubobjects.exists_factorization_of_yoneda`).
3. A map `j(d) ⟶ π^* j(c, R)` is an edge `w : π(d) ⟶ (c, R)` of `Cov(C)`. The edge `ε ∘ w` lifts to
   an edge `m : d ⟶ s⁺(c)` of `C⁺` whose arrow component is a square `(ρ(w) ∘ h, h)` in
   `Fun(Δ¹, C)`, where `h` is the arrow of `d`. Its source component lies in `R`, because `h` lies
   in the sieve of `π(d)` and `w` is a morphism of `Cov(hC)`.

## Main results

- `CoveringSievePlus.plusUnitFactors : PlusUnitFactors J`, unconditionally.
- `CoveringSievePlus.plusFiller : PlusFiller J`, unconditionally.
- `CoveringSievePlus.isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_exists_plusStable`:
  HTT Proposition 6.2.2.7 from `∃ κ, PlusStable J κ` alone. `PlusStable` is not proved here.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v u

namespace HigherToposTheory

noncomputable section

local notation "ho" => SSet.HomotopyCategory.homMk

namespace CoveringSievePlus

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

/-! ### Sieves along edges of `Cov(C)` -/

/-- The morphism of `Cov(hC)` underlying an edge of `Cov(C)`. -/
private def covHom {a b : (covInfinityCat J) _⦋0⦌} (w : Edge a b) :
    chosenCover J a ⟶ chosenCover J b :=
  nerve.homEquiv (w.map (pullback.snd (nerveAdjunction.unit.app C)
    (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J)))))

set_option backward.isDefEq.respectTransparency false in
private theorem arrowMk_covHom {a b : (covInfinityCat J) _⦋0⦌} (w : Edge a b) :
    Arrow.mk (covHom J w).hom = Arrow.mk (ho (w.map (covForget J))) := by
  let s := (w.map (pullback.snd (nerveAdjunction.unit.app C)
    (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J))))).edge
  have h₁ : ComposableArrows.mk₁ (covHom J w) = s := (nerve.mk₁_homEquiv_apply _).trans
    (ComposableArrows.arrowEquiv.left_inv s)
  have h₂ : (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J))).app
      (op ⦋1⦌) s = (nerveAdjunction.unit.app C).app (op ⦋1⦌) (w.map (covForget J)).edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := nerveAdjunction.unit.app C)
      (g := nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J))))
      (op ⦋1⦌)) w.edge).symm
  rw [← h₁, nerveMap_app_mk₁, nerveAdjunction_unit_edge] at h₂
  refine (congrArg ComposableArrows.arrowEquiv h₂).trans ?_
  exact Truncated.HomotopyCategory.congr_arrowMk_homMk _ (w.map (covForget J)).toTruncated rfl

omit [C.Quasicategory] in
private theorem eqToHom_comp_eq_of_arrowMk {D : Type*} [Category D] {a b a' b' : D} (f : a ⟶ b)
    (g : a' ⟶ b') (h : Arrow.mk f = Arrow.mk g) (ha : a' = a) (hb : b' = b) :
    eqToHom ha ≫ f = g ≫ eqToHom hb := by
  subst ha hb
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (Arrow.mk_inj _ _).1 h

/-- An edge `w : a ⟶ b` of `Cov(C)` carries arrows of the sieve of `a` to arrows of the sieve of
`b` by composition with `ρ(w)`. -/
private theorem chosenCover_sieve_comp {a b : (covInfinityCat J) _⦋0⦌} (w : Edge a b)
    {x : C.HomotopyCategory} (t : x ⟶ HomotopyCategory.mk ((covForget J).app (op ⦋0⦌) a))
    (ht : (chosenCover J a).sieve (t ≫ eqToHom (chosenCover_obj J a).symm)) :
    (chosenCover J b).sieve
      (t ≫ ho (w.map (covForget J)) ≫ eqToHom (chosenCover_obj J b).symm) := by
  have h : (chosenCover J b).sieve ((t ≫ eqToHom (chosenCover_obj J a).symm) ≫ (covHom J w).hom) :=
    (covHom J w).le_pullback _ ht
  rwa [Category.assoc, eqToHom_comp_eq_of_arrowMk _ _ (arrowMk_covHom J w)] at h

set_option backward.isDefEq.respectTransparency false in
/-- The chosen ordinary cover at the vertex `(c, T)` is `(c, T)`. -/
private theorem chosenCover_coverVertex (c : C _⦋0⦌)
    (T : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c)) :
    chosenCover J (coverVertex J c T) =
      (CovCat.fiberInclusion _ (HomotopyCategory.mk c)).obj T := by
  have h₁ : fiberToCov J c ≫ pullback.snd (nerveAdjunction.unit.app C)
      (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J))) =
      nerveMap (CovCat.fiberInclusion (infinityGrothendieckTopologyEquivHomotopy C J)
        (HomotopyCategory.mk c)) := by
    unfold fiberToCov covInfinityCatFiberIso
    rw [Category.assoc]
    exact IsPullback.isoIsPullback_inv_fst _ _ _ _
  exact (congrArg (fun f : nerve (CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J)
      (HomotopyCategory.mk c)) ⟶ nerve (CovCat (infinityGrothendieckTopologyEquivHomotopy C J)) ↦
    nerveEquiv (f.app (op ⦋0⦌) (nerveEquiv.symm T))) h₁).trans rfl

omit [C.Quasicategory] in
private theorem sieve_of_eq {D : Type u} [SmallCategory.{u} D] {K : GrothendieckTopology D}
    {Y Y' : CovCat K} (hY : Y = Y') {x : D} (f : x ⟶ Y.obj) (hf : Y.sieve f) :
    Y'.sieve (f ≫ eqToHom (congrArg CovCat.obj hY)) := by
  subst hY
  rwa [eqToHom_refl, Category.comp_id]

omit [C.Quasicategory] in
private theorem homMk_comp_eqToHom' {X : SSet.{u + 1}} {a b b' : X _⦋0⦌} (e : Edge a b)
    (h : b = b') : ho e ≫ eqToHom (congrArg HomotopyCategory.mk h) = ho (e.ofEq rfl h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact congrArg _ (Edge.ext rfl)

open SiteSheaves in
/-- An edge `e : d ⟶ c` whose class lies in the sieve `R` gives a factorization of `j(e)` through
the monomorphism `U_R ⟶ j(c)`. -/
private theorem exists_comp_monoOfSieve (c : C _⦋0⦌) (R : ObjectSieve c) {d : C _⦋0⦌}
    (e : Edge d c) (h : ((sieveEquivObjectSieve c).symm R).arrows (ho e)) :
    ∃ k, k ≫ ho ((coveringEdge (monoOfSieve R)).ofEq rfl (monoOfSieve_target R)) =
      ho (yonedaEdge e) := by
  have hS : homotopySieveOfArrow (monoOfSieve R) (monoOfSieve_target R) =
      (sieveEquivObjectSieve c).symm R := homotopySieveOfArrow_monoOfHomotopySieve _
  rw [← hS] at h
  obtain ⟨g, hg⟩ := h
  refine ⟨g, Eq.trans ?_ hg⟩
  exact congrArg (g ≫ ·) (homMk_comp_eqToHom' _ _).symm

/-! ### Edges of `C⁺` -/

section Edges

open ArrowHomotopyComparison SimplicialSquareGluing MonoidalClosed MonoidalCategory

omit [C.Quasicategory] in
/-- **An edge of `Fun(Δ¹, Q)` with a prescribed target edge.** If `r` is an edge between the
targets of two arrows `v` and `w` and `δ` is an edge representing `v ≫ r` and `ℓ ≫ w` for some `ℓ`,
then some edge `v ⟶ w` of `Fun(Δ¹, Q)` has target component exactly `r`. -/
private theorem exists_arrowEdge {Q : SSet.{u}} {v w : ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋0⦌}
    (left : Q.Edge ((arrowEndpoint Q 0).app _ v) ((arrowEndpoint Q 0).app _ w))
    (right : Q.Edge ((arrowEndpoint Q 1).app _ v) ((arrowEndpoint Q 1).app _ w))
    (diagonalEdge : Q.Edge ((arrowEndpoint Q 0).app _ v) ((arrowEndpoint Q 1).app _ w))
    (c10 : Edge.CompStruct (evaluatedEdge v) right diagonalEdge)
    (c01 : Edge.CompStruct left (evaluatedEdge w) diagonalEdge) :
    ∃ e : ((ihom (Δ[1] : SSet.{u})).obj Q).Edge v w,
      (e.map (arrowEndpoint Q 1)).edge = right.edge := by
  let t10 := SSet.yonedaEquiv.symm c10.simplex
  let t01 := SSet.yonedaEquiv.symm c01.simplex
  have h : stdSimplex.δ 1 ≫ t10 = stdSimplex.δ 1 ≫ t01 := by
    simp only [t10, t01, stdSimplex.δ_comp_yonedaEquiv_symm, c10.d₁, c01.d₁]
  let square := glue t10 t01 h
  let edge := SSet.yonedaEquiv (MonoidalClosed.curry square)
  have src : ((ihom (Δ[1] : SSet.{u})).obj Q).δ 1 edge = v := by
    dsimp only [edge]
    rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]
    rw [show SSet.yonedaEquiv (stdSimplex.δ.{u} (1 : Fin 2)) =
        stdSimplex.obj₀Equiv.symm 0 by
      rw [stdSimplex.δ_one_eq_const, ← Category.id_comp (SSet.const _), SSet.yonedaEquiv_comp]
      simp]
    change (MonoidalClosed.curry square).app _ (stdSimplex.obj₀Equiv.symm 0) = v
    rw [← horizontal_curry]
    change SSet.unitHomEquiv _ (curry' (SSet.ι₀ ≫ square)) = v
    simp only [square, horizontal0_glue, t10, stdSimplex.δ_comp_yonedaEquiv_symm, c10.d₂]
    exact unitHomEquiv_curry'_evaluatedEdge v
  have tgt : ((ihom (Δ[1] : SSet.{u})).obj Q).δ 0 edge = w := by
    dsimp only [edge]
    rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]
    rw [show SSet.yonedaEquiv (stdSimplex.δ.{u} (0 : Fin 2)) =
        stdSimplex.obj₀Equiv.symm 1 by
      rw [stdSimplex.δ_zero_eq_const, ← Category.id_comp (SSet.const _), SSet.yonedaEquiv_comp]
      simp]
    change (MonoidalClosed.curry square).app _ (stdSimplex.obj₀Equiv.symm 1) = w
    rw [← horizontal_curry]
    change SSet.unitHomEquiv _ (curry' (SSet.ι₁ ≫ square)) = w
    simp only [square, horizontal1_glue, t01, stdSimplex.δ_comp_yonedaEquiv_symm, c01.d₀]
    exact unitHomEquiv_curry'_evaluatedEdge w
  refine ⟨Edge.mk edge src tgt, ?_⟩
  change (arrowEndpoint Q 1).app _ (SSet.yonedaEquiv (MonoidalClosed.curry square)) = right.edge
  rw [← SSet.yonedaEquiv_comp, curry_arrowEndpoint]
  simp only [square, vertical1_glue, t10, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
    c10.d₀]

omit [C.Quasicategory] in
/-- Vertices of a pullback of simplicial sets are determined by their two projections. -/
private theorem pullback_vertex_ext {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {p q : (pullback f g) _⦋0⦌} (h₁ : (pullback.fst f g).app _ p = (pullback.fst f g).app _ q)
    (h₂ : (pullback.snd f g).app _ p = (pullback.snd f g).app _ q) : p = q := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact h₁
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact h₂

omit [C.Quasicategory] in
/-- An edge of a pullback from compatible edges of the two factors. -/
private theorem exists_pullbackEdge {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    {p q : (pullback f g) _⦋0⦌}
    (A : Edge ((pullback.fst f g).app _ p) ((pullback.fst f g).app _ q))
    (B : Edge ((pullback.snd f g).app _ p) ((pullback.snd f g).app _ q))
    (h : (A.map f).edge = (B.map g).edge) :
    ∃ e : Edge p q, (e.map (pullback.fst f g)).edge = A.edge ∧
      (e.map (pullback.snd f g)).edge = B.edge := by
  let L : (Δ[1] : SSet.{u}) ⟶ pullback f g :=
    pullback.lift (SSet.yonedaEquiv.symm A.edge) (SSet.yonedaEquiv.symm B.edge) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact h)
  have hfst : (pullback.fst f g).app _ (SSet.yonedaEquiv L) = A.edge := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hsnd : (pullback.snd f g).app _ (SSet.yonedaEquiv L) = B.edge := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  refine ⟨Edge.mk (SSet.yonedaEquiv L) ?_ ?_, hfst, hsnd⟩
  · refine pullback_vertex_ext ?_ ?_
    · rw [SSet.δ_naturality_apply, hfst, A.src_eq]
    · rw [SSet.δ_naturality_apply, hsnd, B.src_eq]
  · refine pullback_vertex_ext ?_ ?_
    · rw [SSet.δ_naturality_apply, hfst, A.tgt_eq]
    · rw [SSet.δ_naturality_apply, hsnd, B.tgt_eq]

omit [C.Quasicategory] in
/-- An edge between vertices of a full subcategory lies in the full subcategory. -/
private theorem exists_fullSubcategoryEdge {X : SSet.{u}} (P : ObjectProperty X.HomotopyCategory)
    {a b : (fullSubcategory X P : SSet.{u}) _⦋0⦌}
    (e : Edge ((fullSubcategory X P).ι.app _ a) ((fullSubcategory X P).ι.app _ b)) :
    ∃ m : Edge a b, (m.map (fullSubcategory X P).ι).edge = e.edge := by
  let f : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm e.edge
  have hv (x : (Δ[1] : SSet.{u}) _⦋0⦌) : P (HomotopyCategory.mk (f.app (op ⦋0⦌) x)) := by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases i
    · have h : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = (fullSubcategory X P).ι.app _ a := by
        rw [← e.src_eq]
        exact (edge_δ_one f).symm.trans (congrArg (X.δ 1) (Equiv.apply_symm_apply _ _))
      rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, h]
      exact (mem_fullSubcategory_obj_zero P _).1 a.2
    · have h : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = (fullSubcategory X P).ι.app _ b := by
        rw [← e.tgt_eq]
        exact (edge_δ_zero f).symm.trans (congrArg (X.δ 0) (Equiv.apply_symm_apply _ _))
      rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, h]
      exact (mem_fullSubcategory_obj_zero P _).1 b.2
  let g := Subcomplex.lift f (range_le_fullSubcategory_of_vertices P f hv)
  have hg : (fullSubcategory X P).ι.app _ (SSet.yonedaEquiv g) = e.edge := by
    rw [← SSet.yonedaEquiv_comp, Subcomplex.lift_ι, Equiv.apply_symm_apply]
  refine ⟨Edge.mk (SSet.yonedaEquiv g) (Subtype.ext ?_) (Subtype.ext ?_), hg⟩
  · exact (SSet.δ_naturality_apply (fullSubcategory X P).ι 1 _).trans
      ((congrArg _ hg).trans e.src_eq)
  · exact (SSet.δ_naturality_apply (fullSubcategory X P).ι 0 _).trans
      ((congrArg _ hg).trans e.tgt_eq)

set_option backward.isDefEq.respectTransparency false in
/-- **Edges of `C⁺`.** Let `d, d'` be vertices of `C⁺` and `B : π(d) ⟶ π(d')` an edge of `Cov(C)`.
If the square formed by the arrows of `d, d'`, an edge `ℓ` between their sources and `ρ(B)` commutes
in `hC`, then there is an edge `m : d ⟶ d'` of `C⁺` with `π(m) = B`, whose source component is the
source component of an edge `A` of `Fun(Δ¹, C)` with target component `ρ(B)`. -/
private theorem exists_plusSiteEdge {d d' : (plusSite J) _⦋0⦌}
    (B : Edge ((projection J).app (op ⦋0⦌) d) ((projection J).app (op ⦋0⦌) d'))
    (left : Edge ((source J).app (op ⦋0⦌) d) ((source J).app (op ⦋0⦌) d'))
    (h : ho (evaluatedEdge (arrow J ((fullSubcategory _ (objects J)).ι.app _ d))) ≫
        ho ((B.map (covForget J)).ofEq (arrow_target J _).symm (arrow_target J _).symm) =
      ho left ≫ ho (evaluatedEdge (arrow J ((fullSubcategory _ (objects J)).ι.app _ d')))) :
    ∃ (m : Edge d d') (A : Edge (arrow J ((fullSubcategory _ (objects J)).ι.app _ d))
        (arrow J ((fullSubcategory _ (objects J)).ι.app _ d'))),
      (m.map (projection J)).edge = B.edge ∧
      (m.map (source J)).edge = (A.map (arrowEndpoint C 0)).edge ∧
      (A.map (arrowEndpoint C 1)).edge = (B.map (covForget J)).edge := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let right := (B.map (covForget J)).ofEq (arrow_target J _).symm (arrow_target J _).symm
  obtain ⟨δ, hδ⟩ := exists_edge_of_homotopyCategory_hom (ho (evaluatedEdge
    (arrow J ((fullSubcategory _ (objects J)).ι.app _ d))) ≫ ho right)
  obtain ⟨c10⟩ := compStruct_of_homMk_comp_eq hδ.symm
  obtain ⟨c01⟩ := compStruct_of_homMk_comp_eq (h.symm.trans hδ.symm)
  obtain ⟨A, hA⟩ := exists_arrowEdge left right δ c10 c01
  obtain ⟨e, he₁, he₂⟩ := exists_pullbackEdge (arrowEndpoint C 1) (covForget J) A B hA
  obtain ⟨m, hm⟩ := exists_fullSubcategoryEdge (objects J) e
  refine ⟨m, A, ?_, ?_, hA⟩
  · change (pullback.snd (arrowEndpoint C 1) (covForget J)).app _
      (m.map (fullSubcategory _ (objects J)).ι).edge = _
    rw [hm]
    exact he₂
  · change (arrowEndpoint C 0).app _
      ((pullback.fst (arrowEndpoint C 1) (covForget J)).app _
        (m.map (fullSubcategory _ (objects J)).ι).edge) = _
    rw [hm]
    exact congrArg _ he₁

end Edges

/-! ### Homotopy classes of transported and degenerate edges -/

section Classes

omit [C.Quasicategory] in
private theorem homMk_ofEq_eq {X : SSet.{v}} {a b a' b' : X _⦋0⦌} (e : Edge a b) (ha : a = a')
    (hb : b = b') : ho (e.ofEq ha hb) =
      eqToHom (congrArg HomotopyCategory.mk ha).symm ≫ ho e ≫
        eqToHom (congrArg HomotopyCategory.mk hb) := by
  subst ha hb
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg _ (Edge.ext rfl)

omit [C.Quasicategory] in
private theorem src_eq_of_degenerate {X : SSet.{v}} {a b : X _⦋0⦌} (e : Edge a b) (z : X _⦋0⦌)
    (he : e.edge = X.σ 0 z) : a = z := by
  rw [← e.src_eq, he]
  exact (Edge.id z).src_eq

omit [C.Quasicategory] in
private theorem tgt_eq_of_degenerate {X : SSet.{v}} {a b : X _⦋0⦌} (e : Edge a b) (z : X _⦋0⦌)
    (he : e.edge = X.σ 0 z) : b = z := by
  rw [← e.tgt_eq, he]
  exact (Edge.id z).tgt_eq

omit [C.Quasicategory] in
/-- A degenerate edge is an identity in the homotopy category. -/
private theorem homMk_eq_eqToHom_of_degenerate {X : SSet.{v}} {a b : X _⦋0⦌} (e : Edge a b)
    (z : X _⦋0⦌) (he : e.edge = X.σ 0 z) :
    ho e = eqToHom (congrArg HomotopyCategory.mk ((src_eq_of_degenerate e z he).trans
      (tgt_eq_of_degenerate e z he).symm)) := by
  have h₁ := src_eq_of_degenerate e z he
  have h₂ := tgt_eq_of_degenerate e z he
  subst h₁ h₂
  obtain rfl : e = Edge.id _ := Edge.ext he
  rw [eqToHom_refl]
  exact HomotopyCategory.homMk_id _

omit [C.Quasicategory] in
private theorem homMk_ofEq_comp_degenerate {X : SSet.{v}} {a b b' : X _⦋0⦌} (f : Edge a b)
    (e : Edge b' b) (z : X _⦋0⦌) (he : e.edge = X.σ 0 z) :
    ho (f.ofEq rfl ((tgt_eq_of_degenerate e z he).trans (src_eq_of_degenerate e z he).symm)) ≫
      ho e = ho f := by
  have h₁ := src_eq_of_degenerate e z he
  have h₂ := tgt_eq_of_degenerate e z he
  subst h₁ h₂
  obtain rfl : e = Edge.id _ := Edge.ext he
  rw [HomotopyCategory.homMk_id, Category.comp_id]
  exact congrArg _ (Edge.ext rfl)

omit [C.Quasicategory] in
private theorem eqToHom_bookkeeping {D : Type*} [Category D] {a b b₁ b₂ c c₁ c₂ c₃ c₄ c₅ z : D}
    (X : a ⟶ b) (W : b₂ ⟶ c) (p₀ : a = a) (p₁ : b = b₁) (p₂ : b₁ = b₂) (p₃ : c = c₁)
    (p₄ : c₁ = c₂) (p₅ : c₂ = c₃) (p₆ : c₃ = c₄) (p₇ : c₄ = z) (q₁ : b = b₂) (q₂ : c = c₅)
    (q₃ : c₅ = z) :
    eqToHom p₀ ≫ ((X ≫ eqToHom p₁ ≫ (eqToHom p₂ ≫ (W ≫ eqToHom p₃) ≫ eqToHom p₄) ≫
      eqToHom p₅) ≫ eqToHom p₆) ≫ eqToHom p₇ =
      ((X ≫ eqToHom q₁) ≫ W ≫ eqToHom q₂) ≫ eqToHom q₃ := by
  subst p₁ p₂ p₃ p₄ p₅ p₆ p₇ q₂
  simp

omit [C.Quasicategory] in
private theorem edge_eq_ofEq {X : SSet.{v}} {a b a' b' : X _⦋0⦌} (e : Edge a b) (e' : Edge a' b')
    (h : e.edge = e'.edge) :
    e = e'.ofEq (e'.src_eq.symm.trans ((congrArg (X.δ 1) h).symm.trans e.src_eq))
      (e'.tgt_eq.symm.trans ((congrArg (X.δ 0) h).symm.trans e.tgt_eq)) :=
  Edge.ext h

end Classes

/-! ### Restriction of presheaves on components -/

section Restriction

open presheaves

omit [C.Quasicategory] in
/-- Restricting a restricted presheaf along an edge `g` is restricting along the image of `g`. -/
private theorem mapπ₀_kanRestriction_restrict_edge {A B : SSet.{u}} (f : A ⟶ B)
    (X : (presheaves B) _⦋0⦌) {d c : A _⦋0⦌} (g : A.Edge d c)
    (x : π₀ (kanValue X (f.app (op ⦋0⦌) c)).obj) :
    mapπ₀ (kanRestriction ((restrict f).app (op ⦋0⦌) X) g).hom
        (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (kanValue_restrict f X c).symm) x) =
      cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (kanValue_restrict f X d).symm)
        (mapπ₀ (kanRestriction X (g.map f)).hom x) := by
  have h : cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) (value_restrict f X d))
      (mapπ₀ (kanRestriction ((restrict f).app (op ⦋0⦌) X) g).hom
        (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (kanValue_restrict f X c).symm) x)) =
      mapπ₀ (kanRestriction X (g.map f)).hom
        (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) (value_restrict f X c))
          (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (kanValue_restrict f X c).symm) x)) := by
    refine mapπ₀_spacesHom_transport _ _ (value_restrict f X c) (value_restrict f X d) ?_ _
    change (vertexEquiv A ((restrict f).app (op ⦋0⦌) X)).app (op ⦋1⦌)
      (ULift.up (opEdge g).edge) = _
    rw [restrict_vertex]
    rfl
  have h' := h.trans (congrArg (mapπ₀ (kanRestriction X (g.map f)).hom)
    ((cast_cast _ _ x).trans (cast_eq _ x)))
  rw [eq_cast_iff_heq]
  exact (cast_heq _ _).symm.trans (heq_of_eq h')

omit [C.Quasicategory] in
private theorem mapπ₀_kanRestriction_ofEq {A : SSet.{u}} (F : (presheaves A) _⦋0⦌)
    {d c c' : A _⦋0⦌} (g : A.Edge d c) (h : c = c') (x : π₀ (kanValue F c').obj) :
    mapπ₀ (kanRestriction F (g.ofEq rfl h)).hom x =
      mapπ₀ (kanRestriction F g).hom
        (cast (congrArg (fun z ↦ π₀ (kanValue F z).obj) h.symm) x) := by
  subst h
  rfl

omit [C.Quasicategory] in
/-- Restricting the identity of `j(c)` along `g` gives the class of `j(g)`. -/
private theorem mapπ₀_kanRestriction_yonedaPoint [C.Quasicategory] {d c : C _⦋0⦌}
    (g : C.Edge d c) :
    mapπ₀ (kanRestriction (printedYonedaVertex c) g).hom (yonedaPoint c) =
      yonedaClass (ho (SiteSheaves.yonedaEdge g)) := by
  have h := yonedaClass_yonedaEdge_comp g
    ((yonedaClassEquiv c (printedYonedaVertex c)).symm (yonedaPoint c))
  refine (congrArg _ ((yonedaClassEquiv c _).apply_symm_apply (yonedaPoint c))).symm.trans
    (h.symm.trans ?_)
  rw [yonedaClassEquiv_symm_yonedaPoint]
  exact congrArg yonedaClass (Category.comp_id _)

end Restriction

/-! ### The factorization -/

section Factorization

attribute [local instance] quasicategory_covInfinityCat

open presheaves SiteSheaves ArrowHomotopyComparison

omit [C.Quasicategory] in
private theorem isMonomorphism_of_edge_eq {X : SSet.{v}} [X.Quasicategory] {a b a' b' : X _⦋0⦌}
    (e : Edge a b) (e' : Edge a' b') (h : e.edge = e'.edge) (he : IsMonomorphism e) :
    IsMonomorphism e' := by
  have ha : a = a' := e.src_eq.symm.trans ((congrArg (X.δ 1) h).trans e'.src_eq)
  have hb : b = b' := e.tgt_eq.symm.trans ((congrArg (X.δ 0) h).trans e'.tgt_eq)
  subst ha hb
  obtain rfl : e = e' := Edge.ext h
  exact he

/-- The covering sieve `R` on `c` as a vertex of the poset of covering sieves on `c` in `hC`. -/
def coverFiber (c : C _⦋0⦌) (R : ObjectSieve c) (hR : R ∈ J.sieves c) :
    CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c) :=
  ⟨(sieveEquivObjectSieve c).symm R, by
    change sieveEquivObjectSieve c ((sieveEquivObjectSieve c).symm R) ∈ J.sieves c
    rw [OrderIso.apply_symm_apply]
    exact hR⟩

/-- **The factorization hypothesis of `plusUnitFactors_of_factorization`, with `T = R`.** Let `R`
be a covering sieve on `c` and `μ : π^* j(s(c)) ⟶ e^* j(c)` a map sending the identity of `s(c)`
(through `κ_c`) to the identity of `c`. Then `μ ∘ π^* j(ε_R)` factors through
`e^*(i) : e^* U_R ⟶ e^* j(c)` in the homotopy category of `P(C⁺)`.

`e^*(i)` is a monomorphism, so by `SieveSubobjects.exists_factorization_of_yoneda` it is enough to
factor the composite with every map `g : j(d) ⟶ π^* j(c, R)` from a representable. Such a `g` is
an edge `w : π(d) ⟶ (c, R)` of `Cov(C)`. Lifting `ε ∘ w` to an edge `m : d ⟶ s⁺(c)` of `C⁺` gives
`g ∘ π^* j(ε) = κ_c ∘ j(m)`, so the composite with `μ` is the class of the source component
`e(m) : e(d) ⟶ c`. Up to homotopy `e(m)` is `ρ(w) ∘ h` for the arrow `h` of `d`, which lies in `R`
because `h` lies in the sieve of `π(d)` and `w` is a morphism of `Cov(hC)`. So `j(e(m))` factors
through `U_R`. -/
theorem factorization_coverFiber (c : C _⦋0⦌) (R : ObjectSieve c) (hR : R ∈ J.sieves c)
    (μ : HomotopyCategory.mk (X := presheaves (plusSite J))
        ((projectionRestriction J).app (op ⦋0⦌)
          (printedYonedaVertex ((maximalCoverSection J).app (op ⦋0⦌) c))) ⟶
        HomotopyCategory.mk ((sourceRestriction J).app (op ⦋0⦌) (printedYonedaVertex c)))
    (hμ : yonedaClass (identityPlusYoneda J c ≫ μ) =
      identitySourceCast J c (printedYonedaVertex c) (yonedaPoint c)) :
    ∃ ψ : HomotopyCategory.mk (X := presheaves (plusSite J))
        ((projectionRestriction J).app (op ⦋0⦌)
          (printedYonedaVertex (coverVertex J c (coverFiber J c R hR)))) ⟶
        HomotopyCategory.mk ((sourceRestriction J).app (op ⦋0⦌) (edgeSource (monoOfSieve R))),
      ψ ≫ ho (((coveringEdge (monoOfSieve R)).ofEq rfl (monoOfSieve_target R)).map
          (sourceRestriction J)) =
        ho ((yonedaEdge (coverEdge J c (coverFiber J c R hR))).map (projectionRestriction J)) ≫
          μ := by
  let : (plusSite J).Quasicategory := plusSite_quasicategory J
  let T := coverFiber J c R hR
  let y := coverVertex J c T
  let i := (coveringEdge (monoOfSieve R)).ofEq rfl (monoOfSieve_target R)
  have hi : IsMonomorphism i :=
    isMonomorphism_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (monoOfSieve R))) i rfl
      (isMonomorphism_monoOfSieve R)
  have hm : IsMonomorphism (i.map (sourceRestriction J)) :=
    HomotopyCategorySheaves.isMonomorphism_restrict (source J) hi
  refine SieveSubobjects.exists_factorization_of_yoneda hm _ fun d g ↦ ?_
  rw [exists_comp_eq_iff_yonedaClass_mem_range]
  -- The class of `g` is that of an edge `w : π(d) ⟶ (c, R)` of `Cov(C)`.
  obtain ⟨w, hw⟩ : ∃ w : Edge ((projection J).app (op ⦋0⦌) d) y, yonedaClass g =
      cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
        (kanValue_restrict (projection J) (printedYonedaVertex y) d).symm)
        (yonedaClass (ho (yonedaEdge w))) := by
    obtain ⟨φ, hφ⟩ := (bijective_yonedaClass _ _).2 (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
      (kanValue_restrict (projection J) (printedYonedaVertex y) d)) (yonedaClass g))
    obtain ⟨w, rfl⟩ := SieveSubobjects.exists_homMk_yonedaEdge_eq φ
    refine ⟨w, ?_⟩
    change yonedaClass g = cast _ (yonedaClass (ho (SieveSubobjects.yonedaEdge w)))
    rw [hφ, cast_cast, cast_eq]
  -- The composite `ε ∘ w`.
  obtain ⟨b', hb'⟩ := exists_edge_of_homotopyCategory_hom (ho w ≫ ho (coverEdge J c T))
  let t₀ := identityPlusVertex J c
  let b := b'.ofEq rfl (projection_identityPlusVertex J c).symm
  let v := arrow J ((fullSubcategory _ (objects J)).ι.app _ d)
  let v₀ := arrow J ((fullSubcategory _ (objects J)).ι.app _ t₀)
  have hv₀ : (evaluatedEdge v₀).edge = C.σ 0 c := identityArrowSection_edge J c
  obtain ⟨δ, hδ⟩ := exists_edge_of_homotopyCategory_hom (ho (evaluatedEdge v) ≫
    ho ((b.map (covForget J)).ofEq (arrow_target J _).symm (arrow_target J _).symm))
  let left : Edge ((source J).app (op ⦋0⦌) d) ((source J).app (op ⦋0⦌) t₀) :=
    δ.ofEq rfl ((tgt_eq_of_degenerate _ c hv₀).trans (src_eq_of_degenerate _ c hv₀).symm)
  have hleft : ho left ≫ ho (evaluatedEdge v₀) = ho δ :=
    homMk_ofEq_comp_degenerate δ (evaluatedEdge v₀) c hv₀
  obtain ⟨m, A, hmπ, hms, hA⟩ := exists_plusSiteEdge J b left (hδ.symm.trans hleft.symm)
  have hmπ' : m.map (projection J) = b := Edge.ext hmπ
  -- The class of `ε ∘ w` at `π(d)`.
  have hL : mapπ₀ (kanValueMap ((yonedaEdge (coverEdge J c T)).map (projectionRestriction J))
      d).hom (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
        (kanValue_restrict (projection J) (printedYonedaVertex y) d).symm)
        (yonedaClass (ho (yonedaEdge w)))) =
      cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (kanValue_restrict (projection J)
        (printedYonedaVertex ((maximalCoverSection J).app (op ⦋0⦌) c)) d).symm)
        (yonedaClass (ho (yonedaEdge b'))) := by
    have h := mapπ₀_kanValueMap_restrict (projection J) (yonedaEdge (coverEdge J c T)) d
      (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
        (kanValue_restrict (projection J) (printedYonedaVertex y) d).symm)
        (yonedaClass (ho (yonedaEdge w))))
    rw [eq_cast_iff_heq]
    refine (cast_heq _ _).symm.trans (heq_of_eq (h.trans ?_))
    rw [cast_cast, cast_eq]
    exact (yonedaClass_comp _ _).symm.trans
      (congrArg yonedaClass (homMk_yonedaEdge_comp_iff.2 hb'.symm))
  have hR : mapπ₀ (kanRestriction ((projectionRestriction J).app (op ⦋0⦌)
      (printedYonedaVertex ((maximalCoverSection J).app (op ⦋0⦌) c))) m).hom
        (identityPlusCast J c _ (yonedaPoint _)) =
      cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (kanValue_restrict (projection J)
        (printedYonedaVertex ((maximalCoverSection J).app (op ⦋0⦌) c)) d).symm)
        (yonedaClass (ho (yonedaEdge b'))) := by
    have e₁ : identityPlusCast J c (printedYonedaVertex ((maximalCoverSection J).app (op ⦋0⦌) c))
        (yonedaPoint _) =
        cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (kanValue_restrict (projection J)
          (printedYonedaVertex ((maximalCoverSection J).app (op ⦋0⦌) c)) t₀).symm)
          (cast (congrArg (fun z ↦ π₀ (kanValue (printedYonedaVertex
            ((maximalCoverSection J).app (op ⦋0⦌) c)) z).obj)
            (projection_identityPlusVertex J c).symm) (yonedaPoint _)) :=
      (cast_cast _ _ _).symm
    rw [e₁]
    refine (mapπ₀_kanRestriction_restrict_edge (projection J) _ m _).trans ?_
    rw [hmπ']
    refine congrArg _ ((mapπ₀_kanRestriction_ofEq _ b' _ _).trans ?_)
    exact (congrArg _ ((cast_cast _ _ _).trans (cast_eq _ _))).trans
      (mapπ₀_kanRestriction_yonedaPoint b')
  have claim₁ : g ≫ ho ((yonedaEdge (coverEdge J c T)).map (projectionRestriction J)) =
      ho (yonedaEdge m) ≫ identityPlusYoneda J c := by
    apply (bijective_yonedaClass d _).1
    have hκ : yonedaClass (identityPlusYoneda J c) = identityPlusCast J c _ (yonedaPoint _) :=
      (yonedaClassEquiv _ _).apply_symm_apply _
    rw [yonedaClass_comp, yonedaClass_yonedaEdge_comp, hw, hκ, hL, hR]
  -- The source component of `m`.
  let eₛ : Edge ((source J).app (op ⦋0⦌) d) c :=
    (m.map (source J)).ofEq rfl (source_identityPlusVertex J c)
  have claim₂ : yonedaClass (g ≫ ho ((yonedaEdge (coverEdge J c T)).map (projectionRestriction J)) ≫
      μ) = cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
        (kanValue_restrict (source J) (printedYonedaVertex c) d).symm)
        (yonedaClass (ho (yonedaEdge eₛ))) := by
    rw [← Category.assoc, claim₁, Category.assoc, yonedaClass_yonedaEdge_comp, hμ]
    have e₁ : identitySourceCast J c (printedYonedaVertex c) (yonedaPoint c) =
        cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (kanValue_restrict (source J)
          (printedYonedaVertex c) t₀).symm)
          (cast (congrArg (fun z ↦ π₀ (kanValue (printedYonedaVertex c) z).obj)
            (source_identityPlusVertex J c).symm) (yonedaPoint c)) :=
      (cast_cast _ _ _).symm
    rw [e₁]
    refine (mapπ₀_kanRestriction_restrict_edge (source J) _ m _).trans (congrArg _ ?_)
    have hs : m.map (source J) = eₛ.ofEq rfl (source_identityPlusVertex J c).symm := Edge.ext rfl
    rw [hs]
    refine (mapπ₀_kanRestriction_ofEq _ eₛ _ _).trans ?_
    exact (congrArg _ ((cast_cast _ _ _).trans (cast_eq _ _))).trans
      (mapπ₀_kanRestriction_yonedaPoint eₛ)
  have hsieve : ((sieveEquivObjectSieve c).symm R).arrows (ho eₛ) := by
    let x := (fullSubcategory _ (objects J)).ι.app (op ⦋0⦌) d
    have hd : arrowInCover J x := (mem_fullSubcategory_obj_zero (objects J) _).1 d.2
    let t := ho (evaluatedEdge v) ≫ eqToHom (congrArg HomotopyCategory.mk (arrow_target J x))
    have ht : (chosenCover J (cover J x)).sieve
        (t ≫ eqToHom (chosenCover_obj J (cover J x)).symm) := by
      rw [Category.assoc, eqToHom_trans]
      exact hd
    have h₁ := chosenCover_sieve_comp J w t ht
    have h₂ := sieve_of_eq (chosenCover_coverVertex J c T) _ h₁
    have hb'ρ : ho (b'.map (covForget J)) =
        ho (w.map (covForget J)) ≫ ho ((coverEdge J c T).map (covForget J)) := by
      obtain ⟨cs⟩ := compStruct_of_homMk_comp_eq hb'.symm
      exact (HomotopyCategory.homMk_comp_homMk (cs.map (covForget J))).symm
    have hε := homMk_eq_eqToHom_of_degenerate _ c (coverEdge_map_covForget J c T)
    have hbρ := (congrArg (fun e ↦ ho e) (edge_eq_ofEq (b.map (covForget J))
      (b'.map (covForget J)) rfl)).trans (homMk_ofEq_eq _ _ _)
    have hA₁ := (congrArg (fun e ↦ ho e) (edge_eq_ofEq _ _ hA)).trans (homMk_ofEq_eq _ _ _)
    have hv₀' := homMk_eq_eqToHom_of_degenerate (evaluatedEdge v₀) c hv₀
    have sq : ho (A.map (arrowEndpoint C 0)) ≫ ho (evaluatedEdge v₀) =
        ho (evaluatedEdge v) ≫ ho (A.map (arrowEndpoint C 1)) := by
      have := evaluatedEdge_naturality (ho A)
      rwa [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at this
    have hms' : ho (m.map (source J)) = ho (A.map (arrowEndpoint C 0)) := congrArg _ (Edge.ext hms)
    have hes := homMk_ofEq_eq (m.map (source J)) rfl (source_identityPlusVertex J c)
    rw [hv₀', comp_eqToHom_iff] at sq
    have key : ho eₛ = (t ≫ ho (w.map (covForget J)) ≫
        eqToHom (chosenCover_obj J y).symm) ≫ eqToHom (congrArg CovCat.obj
          (chosenCover_coverVertex J c T)) := by
      rw [hes, hms', sq, hA₁]
      erw [hbρ, hb'ρ, hε]
      exact eqToHom_bookkeeping (D := C.HomotopyCategory) (ho (evaluatedEdge v))
        (ho (w.map (covForget J))) _ _ _ _ _ _ _ _ _ _ _
    rw [key]
    exact h₂
  obtain ⟨k, hk⟩ := exists_comp_monoOfSieve c R eₛ hsieve
  obtain ⟨s₀, hs₀⟩ := (exists_comp_eq_iff_yonedaClass_mem_range i _).1 ⟨k, hk⟩
  rw [claim₂]
  refine ⟨cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
    (kanValue_restrict (source J) (edgeSource (monoOfSieve R)) d).symm) s₀, ?_⟩
  have h := mapπ₀_kanValueMap_restrict (source J) i d
    (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
      (kanValue_restrict (source J) (edgeSource (monoOfSieve R)) d).symm) s₀)
  rw [eq_cast_iff_heq]
  exact (cast_heq _ _).symm.trans (heq_of_eq (h.trans
    ((congrArg _ ((cast_cast _ _ _).trans (cast_eq _ _))).trans hs₀)))

/-- **HTT Remark 6.2.2.15, the factorization of the plus unit.** For every Grothendieck topology
`J` on `C` and every covering monomorphism `i : U ⟶ j(c)`, the plus unit `u_{j(c)}` factors
through `i†` in the homotopy category of `P(C)`. -/
theorem plusUnitFactors : PlusUnitFactors J :=
  plusUnitFactors_of_factorization J fun c R hR ↦
    ⟨coverFiber J c R hR, factorization_coverFiber J c R hR⟩

/-- **The filler of HTT Remark 6.2.2.15** exists for every Grothendieck topology. -/
theorem plusFiller : PlusFiller J :=
  plusFiller_iff_plusUnitFactors.2 (plusUnitFactors J)

/-- **HTT Proposition 6.2.2.7, assuming only the stability of the transfinite plus
construction.** If `PlusStable J κ` holds for some `κ`, then `Shv(C) ⊆ P(C)` is a topological
localization and `Shv(C)` is an ∞-topos. -/
theorem isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_exists_plusStable
    (h : ∃ κ : Cardinal.{u}, PlusStable J κ) :
    IsTopologicalReflectiveSubcategory.{u + 1, u} (siteSheafProperty J) ∧
      IsInfinityTopos.{u, u + 1} (siteSheaves J : SSet.{u + 1}) :=
  let ⟨_, hS⟩ := h
  isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusStable hS
    (plusFiller J)

end Factorization

end CoveringSievePlus

end

end HigherToposTheory
