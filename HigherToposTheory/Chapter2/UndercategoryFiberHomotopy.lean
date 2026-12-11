module

public import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
public import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Empty-diagram and standard-simplex reductions for strict undercategory fibers

HTT Lemma 2.4.5.1 (April 9, 2017, printed pp. 134–135 and PDF pp. 152–153)
starts with the empty diagram and reduces a standard simplex to its final
vertex. The actual strict comparison for the empty diagram is an isomorphism.
For a standard simplex, homotopy invertibility of the actual comparison is
equivalent to that of its restriction to the final vertex.

The proof uses Keima Akasaka's [pinned Kan homotopy category](https://github.com/higher-category-formalization/lean-formalizations/blob/ba4c83f032682e94d5f26aae3cd195a5cb1fcdc8/LeanFormalizations/Quasicategories/KanHomotopyCategory.lean)
and [lift-based homotopy inverse theorem](https://github.com/higher-category-formalization/lean-formalizations/blob/ba4c83f032682e94d5f26aae3cd195a5cb1fcdc8/LeanFormalizations/Quasicategories/KanPullbackHomotopyEquivalence.lean).
-/

public section

open CategoryTheory Limits SSet
open scoped CategoryTheory.Prod Simplicial
open LeanFormalizations.Quasicategories (KanHomotopyCategory HasSimplicialHomotopyInverse
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms)


universe u

namespace HigherToposTheory

noncomputable section

/-- Changing diagram and ambient set twice agrees with changing along their composites. -/
theorem simplicialUndercategoryChange_comp {A B K C D E : SSet.{u}}
    (p : K ⟶ C) {r : B ⟶ D} {s : A ⟶ E} (k : B ⟶ K) (q : C ⟶ D) (h : k ≫ p ≫ q = r)
    (l : A ⟶ B) (t : D ⟶ E) (hr : l ≫ r ≫ t = s) :
    simplicialUndercategoryChange p k q h ≫ simplicialUndercategoryChange r l t hr =
      simplicialUndercategoryChange p (l ≫ k) (q ≫ t) (by simpa only [← h, Category.assoc] using hr) := by
  let W := simplicialUndercategory p
  apply (simplicialUndercategoryHomEquiv s W).injective
  apply Subtype.ext
  have hc := simplicialUndercategoryHomEquiv_change p (l ≫ k) (q ≫ t)
    (r := s) (by simpa only [← h, Category.assoc] using hr) (𝟙 W)
  rw [Category.id_comp] at hc
  rw [simplicialUndercategoryHomEquiv_change, hc]
  have h₁ := simplicialUndercategoryHomEquiv_change p k q h (𝟙 W)
  rw [Category.id_comp] at h₁
  rw [h₁]
  simp only [← Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id]

/-- The strict-fiber change maps compose on the two pullback legs. -/
theorem simplicialUndercategoryFiberChange_comp {A B K C D E : SSet.{u}} (p : K ⟶ C)
    {r : B ⟶ D} {s : A ⟶ E} (k : B ⟶ K) (q : C ⟶ D) (h : k ≫ p ≫ q = r)
    (l : A ⟶ B) (t : D ⟶ E) (hr : l ≫ r ≫ t = s)
    (x : Δ[0] ⟶ C) {y : Δ[0] ⟶ D} {z : Δ[0] ⟶ E} (hy : x ≫ q = y) (hz : y ≫ t = z) :
    simplicialUndercategoryFiberChange p k q h x hy ≫
      simplicialUndercategoryFiberChange r l t hr y hz =
    simplicialUndercategoryFiberChange p (l ≫ k) (q ≫ t)
      (by simpa only [← h, Category.assoc] using hr)
      x (by rw [← Category.assoc, hy, hz]) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, simplicialUndercategoryFiberChange_fst,
      simplicialUndercategoryFiberChange_fst_assoc]
    exact (Category.assoc _ _ _).trans
      (congrArg (pullback.fst (simplicialUndercategoryProjection p) x ≫ ·)
        (simplicialUndercategoryChange_comp p k q h l t hr))
  · simp only [Category.assoc, simplicialUndercategoryFiberChange_snd]


/-- The comparison of strict fibers for an ambient map and the same diagram shape. -/
abbrev simplicialUndercategoryFiberPostcomp {K C D : SSet.{u}} (p : K ⟶ C) (q : C ⟶ D)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialUndercategoryFiber p x ⟶ simplicialUndercategoryFiber (p ≫ q) (x ≫ q) :=
  simplicialUndercategoryFiberChange (r := p ≫ q) p (𝟙 K) q (by simp) x rfl

/-- Changing the ambient simplicial set commutes with restricting the diagram. -/
theorem simplicialUndercategoryFiberRestrict_naturality {A K C D : SSet.{u}}
    (p : K ⟶ C) (q : C ⟶ D) (k : A ⟶ K) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialUndercategoryFiberRestrict p k x ≫ simplicialUndercategoryFiberPostcomp (k ≫ p) q x =
      simplicialUndercategoryFiberPostcomp p q x ≫
        simplicialUndercategoryFiberRestrictTo (p ≫ q) k (Category.assoc k p q).symm (x ≫ q) := by
  unfold simplicialUndercategoryFiberRestrict simplicialUndercategoryFiberPostcomp
    simplicialUndercategoryFiberRestrictTo
  rw [simplicialUndercategoryFiberChange_comp, simplicialUndercategoryFiberChange_comp]
  simp only [Category.id_comp, Category.comp_id]

/-- The strict restriction square for a prescribed diagram equality and ambient change. -/
theorem simplicialUndercategoryFiberRestrictTo_postcomp {A K C D : SSet.{u}}
    (p : K ⟶ C) {r : A ⟶ C} (k : A ⟶ K) (h : k ≫ p = r)
    (q : C ⟶ D) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialUndercategoryFiberRestrictTo p k h x ≫ simplicialUndercategoryFiberPostcomp r q x =
      simplicialUndercategoryFiberPostcomp p q x ≫
        simplicialUndercategoryFiberRestrictTo (p ≫ q) k
          (by rw [← Category.assoc, h]) (x ≫ q) := by
  subst r
  exact simplicialUndercategoryFiberRestrict_naturality p q k x

/-- The point leg of the empty-diagram fiber is the canonical isomorphism with the parameter. -/
theorem isIso_simplicialUndercategoryFiber_snd_of_isInitial {K C : SSet.{u}}
    (hK : IsInitial K) (p : K ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    IsIso (pullback.snd (simplicialUndercategoryProjection p) x) := by
  let : IsIso (simplicialUndercategoryProjection p) :=
    isIso_simplicialUndercategoryProjection_of_isInitial hK p
  infer_instance

/-- The induced map on empty-diagram strict fibers is an isomorphism. -/
theorem isIso_simplicialUndercategoryFiberPostcomp_of_isInitial {K C D : SSet.{u}}
    (hK : IsInitial K) (p : K ⟶ C) (q : C ⟶ D) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    IsIso (simplicialUndercategoryFiberPostcomp p q x) := by
  let : IsIso (pullback.snd (simplicialUndercategoryProjection p) x) :=
    isIso_simplicialUndercategoryFiber_snd_of_isInitial hK p x
  let : IsIso (pullback.snd (simplicialUndercategoryProjection (p ≫ q)) (x ≫ q)) :=
    isIso_simplicialUndercategoryFiber_snd_of_isInitial hK (p ≫ q) (x ≫ q)
  have h : IsIso (simplicialUndercategoryFiberPostcomp p q x ≫
      pullback.snd (simplicialUndercategoryProjection (p ≫ q)) (x ≫ q)) := by
    rw [simplicialUndercategoryFiberPostcomp, simplicialUndercategoryFiberChange_snd]
    infer_instance
  exact IsIso.of_isIso_comp_right (simplicialUndercategoryFiberPostcomp p q x)
    (pullback.snd (simplicialUndercategoryProjection (p ≫ q)) (x ≫ q))

/-- For a standard simplex, the strict-fiber comparison is homotopy invertible exactly
when the comparison at its final vertex is homotopy invertible. -/
theorem hasSimplicialHomotopyInverse_simplicialUndercategoryFiberPostcomp_iff_finalVertex
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {n : ℕ}
    (p : (Δ[n] : SSet.{u}) ⟶ C) (q : C ⟶ D) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    HasSimplicialHomotopyInverse (simplicialUndercategoryFiberPostcomp p q x) ↔
      HasSimplicialHomotopyInverse (simplicialUndercategoryFiberPostcomp
        ((SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) ≫ p)
        q x) := by
  let k : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))
  let X : KanHomotopyCategory.{u} := ⟨_, kanComplex_simplicialUndercategoryFiber p x⟩
  let X' : KanHomotopyCategory.{u} := ⟨_, kanComplex_simplicialUndercategoryFiber (k ≫ p) x⟩
  let Y : KanHomotopyCategory.{u} := ⟨_, kanComplex_simplicialUndercategoryFiber (p ≫ q) (x ≫ q)⟩
  let Y' : KanHomotopyCategory.{u} := ⟨_, kanComplex_simplicialUndercategoryFiber ((k ≫ p) ≫ q) (x ≫ q)⟩
  let a : X.obj ⟶ X'.obj := simplicialUndercategoryFiberRestrict p k x
  let b : Y.obj ⟶ Y'.obj :=
    simplicialUndercategoryFiberRestrictTo (p ≫ q) k (Category.assoc k p q).symm (x ≫ q)
  let f : X.obj ⟶ Y.obj := simplicialUndercategoryFiberPostcomp p q x
  let g : X'.obj ⟶ Y'.obj := simplicialUndercategoryFiberPostcomp (k ≫ p) q x
  have square : a ≫ g = f ≫ b := simplicialUndercategoryFiberRestrict_naturality p q k x
  let a' : X ⟶ X' := KanHomotopyCategory.classOf a
  let b' : Y ⟶ Y' := KanHomotopyCategory.classOf b
  let f' : X ⟶ Y := KanHomotopyCategory.classOf f
  let g' : X' ⟶ Y' := KanHomotopyCategory.classOf g
  have square' : a' ≫ g' = f' ≫ b' := by
    dsimp only [a', g', f', b']
    rw [← KanHomotopyCategory.classOf_comp, ← KanHomotopyCategory.classOf_comp, square]
  have restrict {A B E : SSet.{u}} [E.Quasicategory] {P : B ⟶ E} {R : A ⟶ E}
      (j : A ⟶ B) (hj : IsRightAnodyne j) (e : j ≫ P = R) (y : Δ[0] ⟶ E) :
      HasSimplicialHomotopyInverse (simplicialUndercategoryFiberRestrictTo P j e y) := by
    subst R
    apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact trivialKanFibrations_simplicialUndercategoryFiberRestrict P j hj y
  have hk : IsRightAnodyne k := isRightAnodyne_const_stdSimplex_last n
  have ha : HasSimplicialHomotopyInverse a := restrict k hk rfl x
  have hb : HasSimplicialHomotopyInverse b := restrict k hk (Category.assoc k p q).symm (x ≫ q)
  let : IsIso a' := (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
    (X := X) (Y := X') a).2 ha
  let : IsIso b' := (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
    (X := Y) (Y := Y') b).2 hb
  have iff_f := KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := X) (Y := Y) f
  have iff_g := KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := X') (Y := Y') g
  constructor
  · intro hf
    let : IsIso f' := iff_f.2 hf
    let : IsIso (a' ≫ g') := square'.symm ▸ inferInstanceAs (IsIso (f' ≫ b'))
    exact iff_g.1 (IsIso.of_isIso_comp_left a' g')
  · intro hg
    let : IsIso g' := iff_g.2 hg
    let : IsIso (f' ≫ b') := square' ▸ inferInstanceAs (IsIso (a' ≫ g'))
    exact iff_f.1 (IsIso.of_isIso_comp_right f' b')

end

end HigherToposTheory
