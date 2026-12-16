module Data.DebugTree where

import Prelude hiding (Rational)

import Bwd
import Data.Rational
import Data.Maybe (fromJust)
--import Util ((!?))

-- INVARIANT: The (nested) rationals of `above <>> below` are in order, finite.
--            Neighbours a/b, c/d have the property that bc-ad=1.
data DebugTree h
 = DT
 { header :: h
 , above :: Bwd (Rational, DebugTree h)
 , below :: [(Rational, DebugTree h)]
 }
 deriving Show

up :: DebugTree h -> Maybe (DebugTree h)
up (DT _ B0 _) = Nothing
up (DT h (zx :< x) xs) = Just (DT h zx (x:xs))

dn :: DebugTree h -> Maybe (DebugTree h)
dn (DT _ _ []) = Nothing
dn (DT h zx (x:xs)) = Just (DT h (zx :< x) xs)

whereAmI :: DebugTree h -> Rational
whereAmI (DT { .. }) = lastRat fst above >< firstRat fst below

-- GO TO the spot uniquely identified by the Rational argument.
-- If there's already a child at that spot, extract it and pair with the remaining
-- tree; else Nothing.
goto :: Rational -> DebugTree h -> (DebugTree h, Maybe (DebugTree h))
goto r dt@(DT { .. }) = case (above, below) of
  (zx :< x@(ru, dtu), xs)
   | r < ru -> goto r (dt { above=zx, below=(x:xs) })
   | r == ru -> (dt { above=zx }, Just dtu)
  (zx, x@(rd, dtd):xs)
   | r > rd -> goto r (dt { above=zx :< x, below=xs })
   | r == rd -> (dt { below=xs }, Just dtd)
  _ -> (dt, Nothing)

insertAbove, insertBelow :: DebugTree h -> DebugTree h -> DebugTree h
insertAbove dt child = dt { above=above dt :< (whereAmI dt, child) }
insertBelow dt child = dt { below=(whereAmI dt, child):below dt }

type DebugZipper h = (Bwd (DebugTree h), DebugTree h)

zipRoot :: DebugZipper h -> DebugTree h
zipRoot (dtz, dt) = foldr insertAbove dt dtz

zipChild :: DebugZipper h -> h -> DebugZipper h
zipChild (zx, x) h = (zx :< x, DT h B0 [])

zipPop :: DebugZipper h -> Maybe (DebugZipper h)
zipPop (B0, _) = Nothing
zipPop (zx :< x, dt) = Just (zx, insertAbove x dt)

whereIn :: DebugZipper h -> [Rational]
whereIn (zx, x) = foldr ((:) . whereAmI) [] (zx :< x)

zipChildWithReturn :: DebugZipper h -> h -> (DebugZipper h, [Rational])
zipChildWithReturn zipper h = (zipped, whereIn (fromJust (zipPop zipped)))
 where
  zipped = zipChild zipper h

goInto :: DebugZipper h -> [Rational] -> DebugZipper h
goInto zipper [] = zipper
goInto (zx, x) (r:rs) = case goto r x of
  (x, Nothing) -> (zx, x)
  (x, Just y) -> goInto (zx :< x, y) rs

intoTree :: ([Rational], DebugTree h) -> DebugZipper h
intoTree (rs,dt) = goInto (B0, dt) rs

outoTree :: DebugZipper h -> ([Rational], DebugTree h)
outoTree zipper = (whereIn zipper, zipRoot zipper)
